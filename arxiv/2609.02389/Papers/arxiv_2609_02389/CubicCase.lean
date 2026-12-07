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

public import Papers.arxiv_2609_02389.TwoParent

import Mathlib.Tactic.Abel

/-!
# Cubic Vertices in Maximal Planar Graphs and Two-Card Edge Reconstruction

This module formalizes the structural lemmas on degree-$3$ (cubic) vertices in finite maximal
planar graphs and the complete proof of the cubic case of the class edge-reconstruction bound
(`arXiv:2609.02389v1`, under standard Lean axioms):

* Two adjacent cubic vertices in a maximal planar graph force the graph to be isomorphic to $K_4$
  (`iso_completeGraph_fin_four_of_adj_cubic`).
* In any maximal planar graph other than $K_4$, the cubic vertices form an independent set
  (`not_adj_of_vdeg_eq_three`), and deleting any cubic vertex $v$ yields a maximal planar graph
  $G - v$ in which the three neighbors $a, b, c$ of $v$ are pairwise adjacent and bound a
  triangular face (`isMaximalPlanarGraph_induce_compl_of_vdeg_eq_three`,
  `exists_spherical_rotationMap_face_induce_compl_of_vdeg_eq_three`).
* Every maximal planar graph containing a cubic vertex satisfies $\mathrm{Cern}_{\mathcal{M}}(G)
  \le 2$ (`cernM_le_two_of_exists_vdeg_eq_three`, `cernM_le_two_of_exists_cubic`).

## Main declarations

* `Papers.arxiv_2609_02389.iso_completeGraph_fin_four_of_adj_cubic`
* `Papers.arxiv_2609_02389.not_adj_of_vdeg_eq_three`
* `Papers.arxiv_2609_02389.not_adj_of_vdeg_eq_three_of_five_le`
* `Papers.arxiv_2609_02389.isMaximalPlanarGraph_induce_compl_of_vdeg_eq_three`
* `Papers.arxiv_2609_02389.exists_spherical_rotationMap_face_induce_compl_of_vdeg_eq_three`
* `Papers.arxiv_2609_02389.cubic_independent_and_deleteVertex`
* `Papers.arxiv_2609_02389.cernM_le_two_of_exists_vdeg_eq_three`
* `Papers.arxiv_2609_02389.cernM_le_two_of_exists_cubic`

## Source correspondence

Citing `maximal_planar_edge_reconstruction_v2.tex`
(`arXiv:2609.02389v1`):
* : `iso_completeGraph_fin_four_of_adj_cubic`.
* : `not_adj_of_vdeg_eq_three`,
  `isMaximalPlanarGraph_induce_compl_of_vdeg_eq_three`,
  `exists_spherical_rotationMap_face_induce_compl_of_vdeg_eq_three`,
  `cubic_independent_and_deleteVertex`.
*  and : `cernM_le_two_of_exists_vdeg_eq_three`,
  `cernM_le_two_of_exists_cubic`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2609_02389

open Equiv Equiv.Perm SimpleGraph

universe u

/-! ### 1. Basic Degree Helpers and Four-Face Rigidity (`lem:adjacent-cubic`) -/

section AdjacentCubic

variable {V : Type u}

private lemma vdeg_eq_ncard_neighborSet (G : SimpleGraph V) (v : V) :
    vdeg G v = (G.neighborSet v).ncard := by
  rw [vdeg_def, Nat.card_coe_set_eq]

private lemma four_le_natCard_of_vdeg_eq_three [Finite V] {G : SimpleGraph V} {v : V}
    (hv : vdeg G v = 3) : 4 ≤ Nat.card V := by
  have hnot : v ∉ G.neighborSet v := G.loopless.irrefl v
  have hins : (insert v (G.neighborSet v)).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _), ← vdeg_eq_ncard_neighborSet, hv]
  have hle := Set.ncard_le_ncard (Set.subset_univ (insert v (G.neighborSet v))) (Set.toFinite _)
  rw [hins, Set.ncard_univ] at hle
  exact hle

private lemma natCard_compl_singleton_add_one [Finite V] (v : V) :
    Nat.card ({v}ᶜ : Set V) + 1 = Nat.card V := by
  have h := Set.ncard_sdiff_singleton_add_one (Set.mem_univ v) (Set.toFinite (Set.univ : Set V))
  rw [← Set.compl_eq_univ_sdiff, ← Nat.card_coe_set_eq, Set.ncard_univ] at h
  exact h

private lemma exists_dart_fst_eq [Finite V] {G : SimpleGraph V} {v : V}
    (hv : 1 ≤ vdeg G v) : ∃ d : G.Dart, d.fst = v := by
  have hpos : 0 < (G.neighborSet v).ncard := by rw [← vdeg_eq_ncard_neighborSet]; omega
  obtain ⟨w, hw⟩ := (Set.ncard_pos (Set.toFinite (G.neighborSet v))).mp hpos
  exact ⟨⟨(v, w), hw⟩, rfl⟩

private lemma mem_facePerm_of_face [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) {M : RotationMap G} (hM : M.IsSpherical)
    {T : Set V} {d : G.Dart} {a b c : V}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (hfst : d.fst = a) (hsnd : d.snd = b) (hopp : faceOpp M d = c) (e : G.Dart)
    (he : (e.fst = a ∧ e.snd = b) ∨ (e.fst = b ∧ e.snd = c) ∨ (e.fst = c ∧ e.snd = a)) :
    (M.facePerm e).fst ∈ T ∧ (M.facePerm e).snd ∈ T := by
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hed : e = d := Dart.ext _ _ (Prod.ext (h1.trans hfst.symm) (h2.trans hsnd.symm))
    subst hed
    rw [M.fst_facePerm, hsnd, ← faceOpp_apply, hopp]
    exact ⟨hb, hc⟩
  · have hed : e = M.facePerm d := Dart.ext _ _ (Prod.ext
      (h1.trans (hsnd.symm.trans (M.fst_facePerm d).symm))
      (h2.trans (hopp.symm.trans (faceOpp_apply M d))))
    subst hed
    rw [facePerm_sq_fst, hopp, facePerm_sq_snd hG hM, hfst]
    exact ⟨hc, ha⟩
  · have hed : e = M.facePerm (M.facePerm d) := Dart.ext _ _ (Prod.ext
      (h1.trans (hopp.symm.trans (facePerm_sq_fst M d).symm))
      (h2.trans (hfst.symm.trans (facePerm_sq_snd hG hM d).symm)))
    subst hed
    rw [facePerm_cube hG hM, hfst, hsnd]
    exact ⟨ha, hb⟩

/-- If four pairwise distinct vertices of a maximal planar triangulation carry four oriented facial
triangles whose `12` darts exhaust all ordered pairs among them, then the entire graph has only
those `4` vertices. -/
private lemma card_eq_four_of_four_faces [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) {M : RotationMap G} (hM : M.IsSpherical)
    {v₀ v₁ v₂ v₃ : V} (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    {d₁ d₂ d₃ d₄ : G.Dart}
    (hd₁ : d₁.fst = v₀ ∧ d₁.snd = v₁ ∧ faceOpp M d₁ = v₂)
    (hd₂ : d₂.fst = v₀ ∧ d₂.snd = v₂ ∧ faceOpp M d₂ = v₃)
    (hd₃ : d₃.fst = v₀ ∧ d₃.snd = v₃ ∧ faceOpp M d₃ = v₁)
    (hd₄ : d₄.fst = v₁ ∧ d₄.snd = v₃ ∧ faceOpp M d₄ = v₂) :
    Nat.card V = 4 := by
  let T : Set V := {v₀, v₁, v₂, v₃}
  have hv₀ : v₀ ∈ T := Or.inl rfl
  have hv₁ : v₁ ∈ T := Or.inr (Or.inl rfl)
  have hv₂ : v₂ ∈ T := Or.inr (Or.inr (Or.inl rfl))
  have hv₃ : v₃ ∈ T := Or.inr (Or.inr (Or.inr rfl))
  have hT_card : T.ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (by simp [h01, h02, h03]),
      Set.ncard_insert_of_notMem (by simp [h12, h13]), Set.ncard_pair h23]
  have hV4 : 4 ≤ Nat.card V := by
    have hle := Set.ncard_le_ncard (Set.subset_univ T) (Set.toFinite _)
    rwa [hT_card, Set.ncard_univ] at hle
  let S : Set G.Dart := {e | e.fst ∈ T ∧ e.snd ∈ T}
  have hne : S.Nonempty := ⟨d₁, hd₁.1.symm ▸ hv₀, hd₁.2.1.symm ▸ hv₁⟩
  have hsymm : ∀ e ∈ S, e.symm ∈ S := fun _ he ↦ ⟨he.2, he.1⟩
  have hrot : ∀ e ∈ S, M.rot e ∈ S := by
    intro e he
    have hmeq : M.rot e = M.facePerm e.symm := by rw [M.facePerm_apply, Dart.symm_symm]
    rw [hmeq]
    have hne' : e.symm.fst ≠ e.symm.snd := e.symm.adj.ne
    rcases he.2 with h1 | h1 | h1 | h1 <;> rcases he.1 with h2 | h2 | h2 | h2
    · exact absurd (h1.trans h2.symm) hne'
    · exact mem_facePerm_of_face hG hM hv₀ hv₁ hv₂ hd₁.1 hd₁.2.1 hd₁.2.2 e.symm (Or.inl ⟨h1, h2⟩)
    · exact mem_facePerm_of_face hG hM hv₀ hv₂ hv₃ hd₂.1 hd₂.2.1 hd₂.2.2 e.symm (Or.inl ⟨h1, h2⟩)
    · exact mem_facePerm_of_face hG hM hv₀ hv₃ hv₁ hd₃.1 hd₃.2.1 hd₃.2.2 e.symm (Or.inl ⟨h1, h2⟩)
    · exact mem_facePerm_of_face hG hM hv₀ hv₃ hv₁ hd₃.1 hd₃.2.1 hd₃.2.2 e.symm
        (Or.inr (Or.inr ⟨h1, h2⟩))
    · exact absurd (h1.trans h2.symm) hne'
    · exact mem_facePerm_of_face hG hM hv₀ hv₁ hv₂ hd₁.1 hd₁.2.1 hd₁.2.2 e.symm
        (Or.inr (Or.inl ⟨h1, h2⟩))
    · exact mem_facePerm_of_face hG hM hv₁ hv₃ hv₂ hd₄.1 hd₄.2.1 hd₄.2.2 e.symm (Or.inl ⟨h1, h2⟩)
    · exact mem_facePerm_of_face hG hM hv₀ hv₁ hv₂ hd₁.1 hd₁.2.1 hd₁.2.2 e.symm
        (Or.inr (Or.inr ⟨h1, h2⟩))
    · exact mem_facePerm_of_face hG hM hv₁ hv₃ hv₂ hd₄.1 hd₄.2.1 hd₄.2.2 e.symm
        (Or.inr (Or.inr ⟨h1, h2⟩))
    · exact absurd (h1.trans h2.symm) hne'
    · exact mem_facePerm_of_face hG hM hv₀ hv₂ hv₃ hd₂.1 hd₂.2.1 hd₂.2.2 e.symm
        (Or.inr (Or.inl ⟨h1, h2⟩))
    · exact mem_facePerm_of_face hG hM hv₀ hv₂ hv₃ hd₂.1 hd₂.2.1 hd₂.2.2 e.symm
        (Or.inr (Or.inr ⟨h1, h2⟩))
    · exact mem_facePerm_of_face hG hM hv₀ hv₃ hv₁ hd₃.1 hd₃.2.1 hd₃.2.2 e.symm
        (Or.inr (Or.inl ⟨h1, h2⟩))
    · exact mem_facePerm_of_face hG hM hv₁ hv₃ hv₂ hd₄.1 hd₄.2.1 hd₄.2.2 e.symm
        (Or.inr (Or.inl ⟨h1, h2⟩))
    · exact absurd (h1.trans h2.symm) hne'
  have hall_darts : ∀ e : G.Dart, e ∈ S :=
    mem_of_closed_dartSet (connected_of_isMaximalPlanarGraph hG) M hne hrot hsymm
  have hT_univ : T = Set.univ := by
    ext w
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    have hdeg3 := three_le_ncard_neighborSet_of_isMaximalPlanarGraph hV4 hG w
    obtain ⟨w', hw'⟩ := (Set.ncard_pos (Set.toFinite (G.neighborSet w))).mp (by omega)
    exact (hall_darts ⟨(w, w'), hw'⟩).1
  rw [← Set.ncard_univ, ← hT_univ, hT_card]

private lemma linkVert_cubic_neg_one [Finite V] {G : SimpleGraph V} (M : RotationMap G)
    {d₀ : G.Dart} (hdeg : vdeg G d₀.fst = 3) :
    linkVert M d₀ (-1) = linkVert M d₀ 2 := by
  have hnc : (G.neighborSet d₀.fst).ncard = 3 := by rwa [← vdeg_eq_ncard_neighborSet]
  have h := linkVert_add_ncard M d₀ (-1)
  rw [hnc] at h
  exact h.symm

private lemma linkDart_cubic_neg_one [Finite V] {G : SimpleGraph V} (M : RotationMap G)
    {d₀ : G.Dart} (hdeg : vdeg G d₀.fst = 3) :
    linkDart M d₀ (-1) = linkDart M d₀ 2 := by
  have hnc : (G.neighborSet d₀.fst).ncard = 3 := by rwa [← vdeg_eq_ncard_neighborSet]
  have h := linkDart_add_ncard M d₀ (-1)
  rw [hnc] at h
  exact h.symm

private lemma linkVert_cubic_three [Finite V] {G : SimpleGraph V} (M : RotationMap G)
    {d₀ : G.Dart} (hdeg : vdeg G d₀.fst = 3) :
    linkVert M d₀ 3 = linkVert M d₀ 0 := by
  have hnc : (G.neighborSet d₀.fst).ncard = 3 := by rwa [← vdeg_eq_ncard_neighborSet]
  have h := linkVert_add_ncard M d₀ 0
  rw [hnc] at h
  simpa using h

private lemma neighborSet_cubic_eq_triple [Finite V] {G : SimpleGraph V} (M : RotationMap G)
    {d₀ : G.Dart} (hdeg : vdeg G d₀.fst = 3) :
    G.neighborSet d₀.fst = {linkVert M d₀ 0, linkVert M d₀ 1, linkVert M d₀ 2} := by
  have hnc : (G.neighborSet d₀.fst).ncard = 3 := by rwa [← vdeg_eq_ncard_neighborSet]
  ext w
  simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hw
    obtain ⟨i, hi, rfl⟩ := exists_nat_lt_linkVert_eq M d₀ hw
    rw [hnc] at hi
    have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi_cases with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact adj_linkVert M d₀ 0
    · exact adj_linkVert M d₀ 1
    · exact adj_linkVert M d₀ 2

/-- **Adjacent cubic vertices**: if two degree-$3$ vertices of a
finite maximal planar graph are adjacent, then the graph is isomorphic to $K_4$. -/
theorem iso_completeGraph_fin_four_of_adj_cubic [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) {x y : V} (hxy : G.Adj x y)
    (hx : vdeg G x = 3) (hy : vdeg G y = 3) :
    Nonempty (G ≃g SimpleGraph.completeGraph (Fin 4)) := by
  have hV4 : 4 ≤ Nat.card V := four_le_natCard_of_vdeg_eq_three hx
  obtain ⟨M, hM⟩ := exists_spherical_rotationMap_of_isMaximalPlanarGraph hG
  let d : G.Dart := ⟨(x, y), hxy⟩
  let r : V := faceOpp M d
  let s : V := faceOpp M d.symm
  have hxr : x ≠ r := (faceOpp_ne_fst hG hM d).symm
  have hxs : x ≠ s := (faceOpp_ne_snd M d.symm).symm
  have hyr : y ≠ r := (faceOpp_ne_snd M d).symm
  have hys : y ≠ s := (faceOpp_ne_fst hG hM d.symm).symm
  have hrs : r ≠ s := faceOpp_ne_faceOpp_symm hV4 hG hM d
  have hxr_snd : (linkDart M d 2).snd = r := by
    rw [← linkVert_def, ← linkVert_cubic_neg_one M hx,
      show (-1 : ℤ) = 0 - 1 by norm_num, ← faceOpp_linkDart hG hM d 0, linkDart_zero]
  have hxr_opp : faceOpp M (linkDart M d 2) = s := by
    rw [faceOpp_linkDart hG hM d 2, show (2 : ℤ) - 1 = 0 + 1 by norm_num,
      ← faceOpp_linkDart_symm M d 0, linkDart_zero]
  have hxs_snd : (linkDart M d 1).snd = s := by
    rw [← linkVert_def, show (1 : ℤ) = 0 + 1 by norm_num,
      ← faceOpp_linkDart_symm M d 0, linkDart_zero]
  have hxs_opp : faceOpp M (linkDart M d 1) = y := by
    rw [faceOpp_linkDart hG hM d 1, sub_self, linkVert_def, linkDart_zero]
  have hys_snd : (linkDart M d.symm 2).snd = s := by
    rw [← linkVert_def, ← linkVert_cubic_neg_one M hy,
      show (-1 : ℤ) = 0 - 1 by norm_num, ← faceOpp_linkDart hG hM d.symm 0, linkDart_zero]
  have hys_opp : faceOpp M (linkDart M d.symm 2) = r := by
    rw [faceOpp_linkDart hG hM d.symm 2, show (2 : ℤ) - 1 = 0 + 1 by norm_num,
      ← faceOpp_linkDart_symm M d.symm 0, linkDart_zero, Dart.symm_symm]
  have hcard4 : Nat.card V = 4 :=
    card_eq_four_of_four_faces hG hM hxy.ne hxr hxs hyr hys hrs
      (d₁ := d) (d₂ := linkDart M d 2) (d₃ := linkDart M d 1) (d₄ := linkDart M d.symm 2)
      ⟨rfl, rfl, rfl⟩
      ⟨linkDart_fst M d 2, hxr_snd, hxr_opp⟩
      ⟨linkDart_fst M d 1, hxs_snd, hxs_opp⟩
      ⟨linkDart_fst M d.symm 2, hys_snd, hys_opp⟩
  exact iso_completeGraph_fin_four_of_card_four hcard4 hG

end AdjacentCubic

/-! ### 2. Independence of Cubic Vertices and Cubic Vertex Deletion (`cor:cubic-independent`) -/

section CubicIndependentAndDeleteVertex

variable {V : Type u}

/-- **Independence of cubic vertices** (, part 1): in any maximal
planar graph not isomorphic to $K_4$, no two cubic vertices are adjacent. -/
theorem not_adj_of_vdeg_eq_three [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) (hK4 : ¬ Nonempty (G ≃g SimpleGraph.completeGraph (Fin 4)))
    {x y : V} (hx : vdeg G x = 3) (hy : vdeg G y = 3) : ¬ G.Adj x y :=
  fun hxy ↦ hK4 (iso_completeGraph_fin_four_of_adj_cubic hG hxy hx hy)

/-- In any maximal planar graph on at least `5` vertices, no two cubic vertices are adjacent. -/
theorem not_adj_of_vdeg_eq_three_of_five_le [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) (hV : 5 ≤ Nat.card V)
    {x y : V} (hx : vdeg G x = 3) (hy : vdeg G y = 3) : ¬ G.Adj x y := by
  refine not_adj_of_vdeg_eq_three hG ?_ hx hy
  rintro ⟨e⟩
  have hc : Nat.card V = 4 := by
    simpa [Nat.card_eq_fintype_card] using Nat.card_congr e.toEquiv
  omega

private lemma connected_induce_compl_of_twoConnected [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (hV : 4 ≤ Nat.card V) (v : V) :
    (G.induce ({v}ᶜ : Set V)).Connected := by
  have hpre : (G.induce ({v}ᶜ : Set V)).Preconnected :=
    (SimpleGraph.isVertexConnected_iff.mp h2).2 (by simp)
  have hpos : 0 < Nat.card ({v}ᶜ : Set V) := by
    have := natCard_compl_singleton_add_one v
    omega
  have _ : Nonempty ({v}ᶜ : Set V) := Nat.card_pos_iff.mp hpos |>.1
  exact ⟨hpre⟩

private lemma edgeSet_ncard_induce_compl_add_vdeg [Finite V] {G : SimpleGraph V} (v : V) :
    (G.induce ({v}ᶜ : Set V)).edgeSet.ncard + vdeg G v = G.edgeSet.ncard := by
  let T := G.induce ({v}ᶜ : Set V)
  let E₁ : Set (Sym2 V) := Sym2.map Subtype.val '' T.edgeSet
  let E₂ : Set (Sym2 V) := (fun w : V ↦ s(v, w)) '' G.neighborSet v
  have hE₁ : E₁.ncard = T.edgeSet.ncard :=
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hinj₂ : Function.Injective (fun w : V ↦ s(v, w)) := by
    intro w₁ w₂ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact h2.trans h1
  have hE₂ : E₂.ncard = vdeg G v := by
    rw [vdeg_eq_ncard_neighborSet]
    exact Set.ncard_image_of_injective _ hinj₂
  have hdisj : Disjoint E₁ E₂ := by
    rw [Set.disjoint_left]
    rintro _ ⟨e, _, rfl⟩ ⟨w, _, hw⟩
    induction e using Sym2.ind with | _ a b =>
    change s(v, w) = s(a.1, b.1) at hw
    rw [Sym2.eq_iff] at hw
    rcases hw with ⟨ha, _⟩ | ⟨hb, _⟩
    · exact a.2 ha.symm
    · exact b.2 hb.symm
  have hunion : G.edgeSet = E₁ ∪ E₂ := by
    ext e
    induction e using Sym2.ind with | _ x y =>
    constructor
    · intro hxy
      have hadj : G.Adj x y := hxy
      by_cases hx : x = v
      · subst hx
        exact Or.inr ⟨y, hadj, rfl⟩
      · by_cases hy : y = v
        · subst hy
          exact Or.inr ⟨x, hadj.symm, Sym2.eq_swap⟩
        · exact Or.inl ⟨s(⟨x, hx⟩, ⟨y, hy⟩), hadj, rfl⟩
    · rintro (⟨e', he', heq⟩ | ⟨w, hw, heq⟩)
      · rw [← heq]
        induction e' using Sym2.ind with | _ a b => exact he'
      · rw [← heq]
        exact hw
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite E₁) (Set.toFinite E₂), hE₁, hE₂]

/-- Deleting a cubic vertex `v` from a finite maximal planar graph `G` yields a maximal planar
graph `G - v` (, part 2) whose spherical rotation map carries the
three pairwise-adjacent neighbors `a, b, c` of `v` as a single triangular face. -/
theorem exists_spherical_rotationMap_face_induce_compl_of_vdeg_eq_three [Finite V]
    {G : SimpleGraph V} (hG : G.IsMaximalPlanarGraph) {v : V} (hv : vdeg G v = 3) :
    (G.induce ({v}ᶜ : Set V)).IsMaximalPlanarGraph ∧
      ∃ (M' : RotationMap (G.induce ({v}ᶜ : Set V)))
        (a b c : ({v}ᶜ : Set V)),
        M'.IsSpherical ∧
        a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
        G.neighborSet v = {a.1, b.1, c.1} ∧
        ∃ (hac : (G.induce ({v}ᶜ : Set V)).Adj a c)
          (hcb : (G.induce ({v}ᶜ : Set V)).Adj c b)
          (hba : (G.induce ({v}ᶜ : Set V)).Adj b a),
          let d_ac : (G.induce ({v}ᶜ : Set V)).Dart := ⟨(a, c), hac⟩
          let d_cb : (G.induce ({v}ᶜ : Set V)).Dart := ⟨(c, b), hcb⟩
          let d_ba : (G.induce ({v}ᶜ : Set V)).Dart := ⟨(b, a), hba⟩
          M'.facePerm d_ac = d_cb ∧ M'.facePerm d_cb = d_ba ∧ M'.facePerm d_ba = d_ac := by
  have hV4 : 4 ≤ Nat.card V := four_le_natCard_of_vdeg_eq_three hv
  have hconnG : G.Connected := connected_of_isMaximalPlanarGraph hG
  have _ : Nonempty G.Dart := nonempty_dart_of_isMaximalPlanarGraph hG
  have h2 : G.IsVertexConnected 2 := isVertexConnected_two_of_isMaximalPlanarGraph_all hG
  obtain ⟨M, hM⟩ := exists_spherical_rotationMap_of_isMaximalPlanarGraph hG
  obtain ⟨d₀, hd₀⟩ := exists_dart_fst_eq (G := G) (v := v) (by omega)
  have hdeg₀ : vdeg G d₀.fst = 3 := hd₀ ▸ hv
  have hnc₀ : (G.neighborSet d₀.fst).ncard = 3 := by rwa [← vdeg_eq_ncard_neighborSet]
  let a₀ : V := linkVert M d₀ 0
  let b₀ : V := linkVert M d₀ 1
  let c₀ : V := linkVert M d₀ 2
  have ha_adj : G.Adj v a₀ := hd₀ ▸ adj_linkVert M d₀ 0
  have hb_adj : G.Adj v b₀ := hd₀ ▸ adj_linkVert M d₀ 1
  have hc_adj : G.Adj v c₀ := hd₀ ▸ adj_linkVert M d₀ 2
  let a : ({v}ᶜ : Set V) := ⟨a₀, ha_adj.ne.symm⟩
  let b : ({v}ᶜ : Set V) := ⟨b₀, hb_adj.ne.symm⟩
  let c : ({v}ᶜ : Set V) := ⟨c₀, hc_adj.ne.symm⟩
  have hab_ne : a ≠ b := fun h ↦ by
    have := linkVert_inj_nat M d₀ (i := 0) (j := 1) (by omega) (by omega) (congrArg Subtype.val h)
    omega
  have hbc_ne : b ≠ c := fun h ↦ by
    have := linkVert_inj_nat M d₀ (i := 1) (j := 2) (by omega) (by omega) (congrArg Subtype.val h)
    omega
  have hca_ne : c ≠ a := fun h ↦ by
    have := linkVert_inj_nat M d₀ (i := 2) (j := 0) (by omega) (by omega) (congrArg Subtype.val h)
    omega
  have hns : G.neighborSet v = {a.1, b.1, c.1} := by
    change G.neighborSet v = {a₀, b₀, c₀}
    rw [← hd₀]
    exact neighborSet_cubic_eq_triple M hdeg₀
  have hab_G : G.Adj a₀ b₀ := adj_linkVert_add_one hG hM d₀ 0
  have hbc_G : G.Adj b₀ c₀ := adj_linkVert_add_one hG hM d₀ 1
  have hca_G : G.Adj c₀ a₀ := by
    have h := adj_linkVert_add_one hG hM d₀ 2
    rwa [show (2 : ℤ) + 1 = 3 by norm_num, linkVert_cubic_three M hdeg₀] at h
  let T := G.induce ({v}ᶜ : Set V)
  have hconnT : T.Connected := connected_induce_compl_of_twoConnected h2 hV4 v
  have hac : T.Adj a c := hca_G.symm
  have hcb : T.Adj c b := hbc_G.symm
  have hba : T.Adj b a := hab_G.symm
  let d_ac : T.Dart := ⟨(a, c), hac⟩
  let d_cb : T.Dart := ⟨(c, b), hcb⟩
  let d_ba : T.Dart := ⟨(b, a), hba⟩
  have _ : Nonempty T.Dart := ⟨d_ac⟩
  let Mp : PlanarMap G := toPlanarMap_of_isSpherical hconnG M hM
  let Mp' : PlanarMap T := Mp.deleteVertex h2 v
  let M' : RotationMap T := ofPlanarMap Mp'
  have hM'_sph : M'.IsSpherical := isSpherical_ofPlanarMap hconnT Mp'
  have hV_T : 3 ≤ Nat.card ({v}ᶜ : Set V) := by
    have := natCard_compl_singleton_add_one v
    omega
  have hedge_T : T.edgeSet.ncard + 6 = 3 * Nat.card ({v}ᶜ : Set V) := by
    have h1 : T.edgeSet.ncard + vdeg G v = G.edgeSet.ncard :=
      edgeSet_ncard_induce_compl_add_vdeg (G := G) v
    have h2' := hG.2.2
    have h3 := natCard_compl_singleton_add_one v
    omega
  have hT_mp : T.IsMaximalPlanarGraph :=
    isMaximalPlanarGraph_of_planarMap hV_T hconnT Mp' hedge_T
  have hMp_face : ∀ d : G.Dart, Mp.facePerm d = M.facePerm d := fun d ↦ by
    rw [PlanarMap.facePerm_apply, M.facePerm_apply]
    rfl
  have hM'_face : ∀ d : T.Dart, M'.facePerm d = Mp'.facePerm d := fun d ↦ by
    rw [M'.facePerm_apply, PlanarMap.facePerm_apply]
    rfl
  have hstep : ∀ (k : ℤ) (d₁ d₂ : T.Dart),
      dartInclCompl v d₁ = M.facePerm (linkDart M d₀ k) →
      dartInclCompl v d₂ = M.facePerm (linkDart M d₀ (k - 1)) →
      M'.facePerm d₁ = d₂ := by
    intro k d₁ d₂ h1 h2'
    apply dartInclCompl_injective v
    rw [hM'_face d₁]
    have hmf : (Mp.facePerm (dartInclCompl v d₁)).snd = v := by
      rw [hMp_face, h1, facePerm_sq_snd hG hM, linkDart_fst, hd₀]
    rw [Mp.deleteVertex_facePerm_of_snd_eq h2 hmf, hMp_face, hMp_face, h1, h2']
    congr 1
    apply Dart.ext
    apply Prod.ext
    · change (M.facePerm (M.facePerm (linkDart M d₀ k))).snd = (linkDart M d₀ (k - 1)).fst
      rw [facePerm_sq_snd hG hM, linkDart_fst, linkDart_fst]
    · change (M.facePerm (M.facePerm (linkDart M d₀ k))).fst = (linkDart M d₀ (k - 1)).snd
      rw [facePerm_sq_fst, faceOpp_linkDart hG hM, linkVert_def]
  have he_ac : dartInclCompl v d_ac = M.facePerm (linkDart M d₀ 0) := by
    apply Dart.ext; apply Prod.ext
    · rw [dartInclCompl_fst, M.fst_facePerm, ← linkVert_def]
    · rw [dartInclCompl_snd, ← faceOpp_apply, faceOpp_linkDart hG hM d₀ 0, zero_sub]
      exact (linkVert_cubic_neg_one M hdeg₀).symm
  have he_ba : dartInclCompl v d_ba = M.facePerm (linkDart M d₀ 1) := by
    apply Dart.ext; apply Prod.ext
    · rw [dartInclCompl_fst, M.fst_facePerm, ← linkVert_def]
    · rw [dartInclCompl_snd, ← faceOpp_apply, faceOpp_linkDart hG hM d₀ 1]
      norm_num
      rfl
  have he_cb : dartInclCompl v d_cb = M.facePerm (linkDart M d₀ 2) := by
    apply Dart.ext; apply Prod.ext
    · rw [dartInclCompl_fst, M.fst_facePerm, ← linkVert_def]
    · rw [dartInclCompl_snd, ← faceOpp_apply, faceOpp_linkDart hG hM d₀ 2]
      norm_num
      rfl
  have hfac1 : M'.facePerm d_ac = d_cb :=
    hstep 0 d_ac d_cb he_ac (by rw [zero_sub, linkDart_cubic_neg_one M hdeg₀]; exact he_cb)
  have hfac2 : M'.facePerm d_cb = d_ba :=
    hstep 2 d_cb d_ba he_cb (by norm_num; exact he_ba)
  have hfac3 : M'.facePerm d_ba = d_ac :=
    hstep 1 d_ba d_ac he_ba (by rw [sub_self]; exact he_ac)
  exact ⟨hT_mp, M', a, b, c, hM'_sph, hab_ne, hbc_ne, hca_ne, hns,
    hac, hcb, hba, hfac1, hfac2, hfac3⟩

/-- Deleting a cubic vertex `v` from a finite maximal planar graph leaves a maximal planar graph
`G.induce ({v}ᶜ : Set V)`. -/
theorem isMaximalPlanarGraph_induce_compl_of_vdeg_eq_three [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) {v : V} (hv : vdeg G v = 3) :
    (G.induce ({v}ᶜ : Set V)).IsMaximalPlanarGraph :=
  (exists_spherical_rotationMap_face_induce_compl_of_vdeg_eq_three hG hv).1

/-- Bundled statement of : in a maximal planar graph not isomorphic
to $K_4$, cubic vertices form an independent set, and deleting any cubic vertex `v` produces a
maximal planar graph `G - v` having the triangle of neighbors of `v` as a face. -/
theorem cubic_independent_and_deleteVertex [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) :
    (¬ Nonempty (G ≃g SimpleGraph.completeGraph (Fin 4)) →
      ∀ x y : V, vdeg G x = 3 → vdeg G y = 3 → ¬ G.Adj x y) ∧
    (∀ v : V, vdeg G v = 3 →
      (G.induce ({v}ᶜ : Set V)).IsMaximalPlanarGraph ∧
        ∃ (M' : RotationMap (G.induce ({v}ᶜ : Set V))) (a b c : ({v}ᶜ : Set V)),
          M'.IsSpherical ∧ a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ G.neighborSet v = {a.1, b.1, c.1} ∧
          ∃ (hac : (G.induce ({v}ᶜ : Set V)).Adj a c)
            (hcb : (G.induce ({v}ᶜ : Set V)).Adj c b)
            (hba : (G.induce ({v}ᶜ : Set V)).Adj b a),
            let d_ac : (G.induce ({v}ᶜ : Set V)).Dart := ⟨(a, c), hac⟩
            let d_cb : (G.induce ({v}ᶜ : Set V)).Dart := ⟨(c, b), hcb⟩
            let d_ba : (G.induce ({v}ᶜ : Set V)).Dart := ⟨(b, a), hba⟩
            M'.facePerm d_ac = d_cb ∧ M'.facePerm d_cb = d_ba ∧ M'.facePerm d_ba = d_ac) :=
  ⟨fun hK4 _ _ hx hy ↦ not_adj_of_vdeg_eq_three hG hK4 hx hy,
   fun _ hv ↦ exists_spherical_rotationMap_face_induce_compl_of_vdeg_eq_three hG hv⟩

private lemma vdeg_induce_compl_of_adj [Finite V] {G : SimpleGraph V} {v w : V}
    (hvw : G.Adj v w) :
    vdeg (G.induce ({v}ᶜ : Set V)) ⟨w, hvw.ne.symm⟩ = vdeg G w - 1 := by
  let T := G.induce ({v}ᶜ : Set V)
  let e : T.neighborSet ⟨w, hvw.ne.symm⟩ ≃ (G.neighborSet w \ {v} : Set V) :=
    { toFun := fun ⟨⟨u, huv⟩, hwu⟩ ↦ ⟨u, hwu, huv⟩
      invFun := fun ⟨u, hwu, huv⟩ ↦ ⟨⟨u, huv⟩, hwu⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have h1 : vdeg T ⟨w, hvw.ne.symm⟩ = (G.neighborSet w \ {v} : Set V).ncard := by
    rw [vdeg_def, Nat.card_congr e, Nat.card_coe_set_eq]
  have h2 := Set.ncard_sdiff_singleton_add_one (hvw.symm : v ∈ G.neighborSet w)
    (Set.toFinite (G.neighborSet w))
  rw [h1, vdeg_eq_ncard_neighborSet G w]
  omega

private lemma card_eq_five_of_adj_four_neighbors [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) {v x y : V} (hv : vdeg G v = 3)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hxy : G.Adj x y)
    (hx4 : vdeg G x = 4) (hy4 : vdeg G y = 4) : Nat.card V = 5 := by
  have hT := isMaximalPlanarGraph_induce_compl_of_vdeg_eq_three hG hv
  have hx3 : vdeg (G.induce ({v}ᶜ : Set V)) ⟨x, hvx.ne.symm⟩ = 3 := by
    rw [vdeg_induce_compl_of_adj hvx, hx4]
  have hy3 : vdeg (G.induce ({v}ᶜ : Set V)) ⟨y, hvy.ne.symm⟩ = 3 := by
    rw [vdeg_induce_compl_of_adj hvy, hy4]
  obtain ⟨φ⟩ := iso_completeGraph_fin_four_of_adj_cubic hT
    (show (G.induce ({v}ᶜ : Set V)).Adj ⟨x, hvx.ne.symm⟩ ⟨y, hvy.ne.symm⟩ from hxy) hx3 hy3
  have hcardT : Nat.card ({v}ᶜ : Set V) = 4 := by
    simpa [Nat.card_eq_fintype_card] using Nat.card_congr φ.toEquiv
  have hadd := natCard_compl_singleton_add_one v
  omega

end CubicIndependentAndDeleteVertex

/-! ### 3. The Cubic Case of Two-Card Reconstruction (`prop:cubic` and `app:cubic`) -/

section CubicReconstruction

variable {V : Type u}

/-- Every boundary edge surrounding a cubic vertex `v` in a maximal planar graph on at least `5`
vertices is flippable, with its opposite vertex lying outside `{v} ∪ N(v)`. -/
private lemma isFlippableDart_boundary_of_vdeg_eq_three [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) (hV5 : 5 ≤ Nat.card V) {M : RotationMap G} (hM : M.IsSpherical)
    {d₀ : G.Dart} (hv : vdeg G d₀.fst = 3) :
    let f := M.facePerm d₀
    f.fst = linkVert M d₀ 0 ∧ f.snd = linkVert M d₀ 2 ∧
      faceOpp M f = d₀.fst ∧ IsFlippableDart M f := by
  intro f
  have hV4 : 4 ≤ Nat.card V := by omega
  have hnc : (G.neighborSet d₀.fst).ncard = 3 := by rwa [← vdeg_eq_ncard_neighborSet]
  let v := d₀.fst
  let a := linkVert M d₀ 0
  let b := linkVert M d₀ 1
  let c := linkVert M d₀ 2
  have ha_eq : d₀.snd = a := by
    change d₀.snd = linkVert M d₀ 0
    rw [linkVert_def, linkDart_zero]
  have hfa : f.fst = a := by rw [M.fst_facePerm, ha_eq]
  have hfc : f.snd = c := by
    rw [← faceOpp_apply, ← linkDart_zero M d₀, faceOpp_linkDart hG hM d₀ 0, zero_sub]
    exact linkVert_cubic_neg_one M hv
  have hfopp : faceOpp M f = v := faceOpp_facePerm hG hM d₀
  have hz_not_mem : faceOpp M f.symm ∉ G.neighborSet v := by
    rw [neighborSet_cubic_eq_triple M hv]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨?_, ?_, ?_⟩
    · intro h
      exact faceOpp_ne_snd M f.symm (h.trans hfa.symm)
    · intro hzb
      have hva : v ≠ a := (adj_linkVert M d₀ 0).ne
      have hvc : v ≠ c := (adj_linkVert M d₀ 2).ne
      have hvb : v ≠ b := (adj_linkVert M d₀ 1).ne
      have hac : a ≠ c := fun h ↦ by
        have := linkVert_inj_nat M d₀ (i := 0) (j := 2) (by omega) (by omega) h
        omega
      have hab : a ≠ b := fun h ↦ by
        have := linkVert_inj_nat M d₀ (i := 0) (j := 1) (by omega) (by omega) h
        omega
      have hcb : c ≠ b := fun h ↦ by
        have := linkVert_inj_nat M d₀ (i := 2) (j := 1) (by omega) (by omega) h
        omega
      have hd₁ : d₀.fst = v ∧ d₀.snd = a ∧ faceOpp M d₀ = c := by
        refine ⟨rfl, ha_eq, ?_⟩
        rw [← linkDart_zero M d₀, faceOpp_linkDart hG hM d₀ 0, zero_sub]
        exact linkVert_cubic_neg_one M hv
      have hd₂ : (linkDart M d₀ 2).fst = v ∧ (linkDart M d₀ 2).snd = c ∧
          faceOpp M (linkDart M d₀ 2) = b := by
        refine ⟨linkDart_fst M d₀ 2, (linkVert_def M d₀ 2).symm, ?_⟩
        rw [faceOpp_linkDart hG hM d₀ 2]
        norm_num
        rfl
      have hd₃ : (linkDart M d₀ 1).fst = v ∧ (linkDart M d₀ 1).snd = b ∧
          faceOpp M (linkDart M d₀ 1) = a := by
        refine ⟨linkDart_fst M d₀ 1, (linkVert_def M d₀ 1).symm, ?_⟩
        rw [faceOpp_linkDart hG hM d₀ 1]
        norm_num
        rfl
      have hd₄ : (M.facePerm f.symm).fst = a ∧ (M.facePerm f.symm).snd = b ∧
          faceOpp M (M.facePerm f.symm) = c := by
        refine ⟨?_, ?_, ?_⟩
        · rw [M.fst_facePerm]; exact hfa
        · rw [← faceOpp_apply]; exact hzb
        · rw [faceOpp_facePerm hG hM]; exact hfc
      have hcard4 := card_eq_four_of_four_faces hG hM hva hvc hvb hac hab hcb hd₁ hd₂ hd₃ hd₄
      omega
    · intro h
      exact faceOpp_ne_fst hG hM f.symm (h.trans hfc.symm)
  have hflip : IsFlippableDart M f :=
    (isFlippableDart_iff_not_adj hV4 hG hM f).mpr (by rw [hfopp]; exact hz_not_mem)
  exact ⟨hfa, hfc, hfopp, hflip⟩

/-- Under the standing contradiction assumption that no subdeck of size at most `2` identifies `G`
within `M`, every edge card of `G` has an isomorphic (and hence degree-count-matching) edge card in
the flip mate `flipGraph M f` of any flippable dart `f`. -/
private lemma all_edgeCards_match_of_not_exists_subdeck [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) {M : RotationMap G} (hM : M.IsSpherical)
    {f : G.Dart} (hf : IsFlippableDart M f)
    (hno : ¬ ∃ S : Multiset UnlabeledGraph, S.card ≤ 2 ∧ IdentifiesWithinM G S) :
    ∀ g ∈ G.edgeSet, ∃ h ∈ (flipGraph M f).edgeSet,
      degCountVec (G.deleteEdges {g}) = degCountVec ((flipGraph M f).deleteEdges {h}) := by
  intro g hg
  let H := flipGraph M f
  by_cases hgf : g = f.edge
  · subst hgf
    refine ⟨s(faceOpp M f, faceOpp M f.symm), ?_, ?_⟩
    · exact (flipGraph_adj_iff hf _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · rw [flipGraph_deleteEdges_newEdge hf]
  · have hne : (⟨f.edge, f.edge_mem⟩ : G.edgeSet) ≠ ⟨g, hg⟩ := fun h ↦
      hgf (congrArg Subtype.val h).symm
    let X₁ := unlabeledClass (G.deleteEdges {f.edge})
    let X₂ := unlabeledClass (G.deleteEdges {g})
    have hnot_lt :
        ¬ (edgeDeck H).count X₂ < ({X₁, X₂} : Multiset UnlabeledGraph).count X₂ := by
      intro hlt
      have hid := identifiesWithinM_pair_of_count_lt hG hM hf hne hlt
      exact hno ⟨{X₁, X₂}, by simp, hid⟩
    have hpos : 1 ≤ ({X₁, X₂} : Multiset UnlabeledGraph).count X₂ :=
      Multiset.count_pos.mpr (by simp)
    have hmem : X₂ ∈ edgeDeck H := Multiset.count_pos.mp (by omega)
    obtain ⟨h, hh, hiso⟩ := mem_edgeDeck_iff.mp hmem
    exact ⟨h, hh, degCountVec_eq_of_iso (unlabeledClass_eq_iff.mp hiso.symm)⟩

/-- Exact formula `(E.2)` for the residual vector `Q_f` of a boundary flip around a cubic vertex
`v`. -/
private lemma residual_boundary_eq [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) {M : RotationMap G} (hM : M.IsSpherical)
    {f : G.Dart} (hf : IsFlippableDart M f) {v : V} (hv : vdeg G v = 3)
    (hfopp : faceOpp M f = v) :
    endpointDegVec G f.edge - endpointDegVec (flipGraph M f) s(v, faceOpp M f.symm) =
      (Finsupp.single (vdeg G f.fst) 1 + Finsupp.single (vdeg G f.snd) 1) -
        (Finsupp.single 4 1 + Finsupp.single (vdeg G (faceOpp M f.symm) + 1) 1) := by
  have hvz : v ≠ faceOpp M f.symm := hfopp ▸ hf.1
  rw [show f.edge = s(f.fst, f.snd) from rfl,
    endpointDegVec_mk_of_ne G f.adj.ne, endpointDegVec_mk_of_ne (flipGraph M f) hvz,
    ← hfopp, vdeg_flipGraph_faceOpp hG hM hf, hfopp, hv, vdeg_flipGraph_faceOpp_symm hG hM hf]

/-- Residual mass `2` is impossible on a maximal planar graph on at least `6` vertices containing
a cubic vertex `v`. -/
private lemma totalMass_posPart_ne_two_of_cubic [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) (hV6 : 6 ≤ Nat.card V) {M : RotationMap G}
    {v a b c : V} (hv : vdeg G v = 3)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    {f : G.Dart} (hf : IsFlippableDart M f)
    (hmatch : ∀ g ∈ G.edgeSet, ∃ h ∈ (flipGraph M f).edgeSet,
      degCountVec (G.deleteEdges {g}) = degCountVec ((flipGraph M f).deleteEdges {h})) :
    totalMass (finsuppPosPart
      (endpointDegVec G f.edge -
        endpointDegVec (flipGraph M f) s(faceOpp M f, faceOpp M f.symm))) ≠ 2 := by
  intro hr2
  have hV4 : 4 ≤ Nat.card V := by omega
  let H := flipGraph M f
  let e' : Sym2 V := s(faceOpp M f, faceOpp M f.symm)
  have he' : e' ∈ H.edgeSet := (flipGraph_adj_iff hf _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hC : degCountVec (G.deleteEdges {f.edge}) = degCountVec (H.deleteEdges {e'}) := by
    rw [flipGraph_deleteEdges_newEdge hf]
  have hall := (residual_dichotomy f.edge_mem he' hC hmatch).1 hr2
  let d₁ := vdeg G f.fst
  let d₂ := vdeg G f.snd
  have hP : finsuppPosPart (endpointDegVec G f.edge - endpointDegVec H e') =
      Finsupp.single d₁ 1 + Finsupp.single d₂ 1 := by
    rw [← hall f.edge f.edge_mem, show f.edge = s(f.fst, f.snd) from rfl,
      endpointDegVec_mk_of_ne G f.adj.ne]
  have hpair : ∀ u w : V, G.Adj u w →
      (vdeg G u = d₁ ∧ vdeg G w = d₂) ∨ (vdeg G u = d₂ ∧ vdeg G w = d₁) := by
    intro u w huw
    have h := hall s(u, w) (G.mem_edgeSet.mpr huw)
    rw [endpointDegVec_mk_of_ne G huw.ne, hP] at h
    exact single_add_single_eq_single_add_single_iff.mp h
  by_cases h12 : d₁ = d₂
  · have hall_deg : ∀ u : V, vdeg G u = d₁ := fun u ↦ by
      have h3 := three_le_ncard_neighborSet_of_isMaximalPlanarGraph hV4 hG u
      obtain ⟨w, hw⟩ := (Set.ncard_pos (Set.toFinite (G.neighborSet u))).mp (by omega)
      rcases hpair u w hw with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exact h.trans h12.symm
    have hd3 : d₁ = 3 := (hall_deg v).symm.trans hv
    let _ : Fintype V := Fintype.ofFinite V
    classical
    have hsum := sum_degrees_of_isMaximalPlanarGraph hG
    have hdeg3 : ∀ u : V, G.degree u = 3 := fun u ↦ by
      rw [← vdeg_eq_degree, hall_deg u, hd3]
    simp_rw [hdeg3, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    rw [← Nat.card_eq_fintype_card] at hsum
    omega
  · rcases hpair a b hab with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩ <;>
      rcases hpair b c hbc with ⟨hb1', hc2⟩ | ⟨hb2', hc1⟩ <;>
      rcases hpair c a hca with ⟨hc1', ha2'⟩ | ⟨hc2', ha1'⟩ <;>
      exact h12 (by omega)

/-- When all three neighbors of `v` have the same degree `p ≥ 5` and mass `2` is excluded, each
boundary opposite `z_f` satisfies `vdeg G z_f = p - 1` and `Q_f = ε_p - ε_4` (`\eqref{eq:allQ}`).
-/
private lemma vdeg_faceOpp_symm_and_residual_of_uniform [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) {M : RotationMap G} (hM : M.IsSpherical)
    {f : G.Dart} (hf : IsFlippableDart M f) {v : V} (hv : vdeg G v = 3)
    (hfopp : faceOpp M f = v) {p : ℕ} (hp5 : 5 ≤ p)
    (hf1 : vdeg G f.fst = p) (hf2 : vdeg G f.snd = p)
    (hne2 : totalMass (finsuppPosPart
      (endpointDegVec G f.edge -
        endpointDegVec (flipGraph M f) s(faceOpp M f, faceOpp M f.symm))) ≠ 2) :
    vdeg G (faceOpp M f.symm) = p - 1 ∧
      endpointDegVec G f.edge -
        endpointDegVec (flipGraph M f) s(v, faceOpp M f.symm) =
          Finsupp.single p 1 - Finsupp.single 4 1 := by
  have hQ := residual_boundary_eq hG hM hf hv hfopp
  rw [hf1, hf2] at hQ
  have htp : vdeg G (faceOpp M f.symm) + 1 = p := by
    by_contra hne
    have hP : finsuppPosPart
        (endpointDegVec G f.edge -
          endpointDegVec (flipGraph M f) s(faceOpp M f, faceOpp M f.symm)) =
        Finsupp.single p 2 := by
      rw [hfopp, hQ]
      ext k
      simp only [finsuppPosPart_apply, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply]
      split_ifs <;> omega
    apply hne2
    rw [hP, totalMass_single]
  refine ⟨by omega, ?_⟩
  rw [hQ, htp]
  abel

/-- Ruling out `p = 5`: on the degree-$5$ cyclic link of `a`, the opposite vertices `z_{ac}` and
`z_{ab}` are consecutive (hence adjacent) degree-$4$ vertices, contradicting that degree-$5$
vertices cover every edge of `G`. -/
private lemma not_vdeg_eq_five_cubic_case [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) {M : RotationMap G} (hM : M.IsSpherical)
    {d₀ : G.Dart}
    (ha5 : vdeg G (linkVert M d₀ 0) = 5)
    (hz_ac : vdeg G (faceOpp M (M.facePerm (linkDart M d₀ 0)).symm) = 4)
    (hz_ab : vdeg G (faceOpp M (M.facePerm (linkDart M d₀ 1)).symm) = 4)
    (hcov : ∀ u w : V, G.Adj u w → vdeg G u = 5 ∨ vdeg G w = 5) : False := by
  let d_a : G.Dart := (linkDart M d₀ 0).symm
  have hd_a_fst : d_a.fst = linkVert M d₀ 0 := by rw [linkVert_def]; rfl
  have hnc_a : (G.neighborSet d_a.fst).ncard = 5 := by
    rw [← vdeg_eq_ncard_neighborSet, hd_a_fst, ha5]
  let e_ac := M.facePerm (linkDart M d₀ 0)
  let e_ba := M.facePerm (linkDart M d₀ 1)
  have hld1 : linkDart M d_a 1 = e_ac := by
    rw [show (1 : ℤ) = 0 + 1 by norm_num, linkDart_add_one, linkDart_zero]
    exact (M.facePerm_apply (linkDart M d₀ 0)).symm
  have hlv2 : linkVert M d_a 2 = faceOpp M e_ac.symm := by
    rw [show (2 : ℤ) = 1 + 1 by norm_num, ← faceOpp_linkDart_symm M d_a 1, hld1]
  have hfe_ba : M.facePerm e_ba = d_a := by
    apply Dart.ext; apply Prod.ext
    · rw [facePerm_sq_fst, faceOpp_linkDart hG hM d₀ 1, sub_self, hd_a_fst]
    · rw [facePerm_sq_snd hG hM, linkDart_fst]
      exact (linkDart_fst M d₀ 0).symm
  have hld_m1 : linkDart M d_a (-1) = e_ba.symm := by
    rw [show (-1 : ℤ) = 0 - 1 by norm_num, linkDart_sub_one, linkDart_zero]
    refine Equiv.Perm.inv_eq_iff_eq.mpr ?_
    rw [← M.facePerm_apply]
    exact hfe_ba.symm
  have hlv3 : linkVert M d_a 3 = faceOpp M e_ba.symm := by
    have hper := linkVert_add_ncard M d_a (-2)
    rw [hnc_a] at hper
    rw [show (3 : ℤ) = -2 + (5 : ℕ) by norm_num, hper,
      show (-2 : ℤ) = -1 - 1 by norm_num, ← faceOpp_linkDart hG hM d_a (-1), hld_m1]
  have hadj_zz : G.Adj (faceOpp M e_ac.symm) (faceOpp M e_ba.symm) := by
    rw [← hlv2, ← hlv3]
    exact adj_linkVert_add_one hG hM d_a 2
  rcases hcov _ _ hadj_zz with h1 | h2
  · exact absurd (hz_ac.symm.trans h1) (by omega)
  · exact absurd (hz_ab.symm.trans h2) (by omega)

/-- Ruling out `p ≥ 6`: matching the card `G - va` in the flip mate `H` of `ab` forces a
degree-$3$--degree-$4$ edge in `H`, whereas every degree-$3$ vertex of `H` is an unchanged cubic
vertex of `G` whose neighbors in `H` all have degree at least `p - 1 ≥ 5`. -/
private lemma not_six_le_p_cubic_case [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) {M : RotationMap G} (hM : M.IsSpherical)
    {v a : V} (hv : vdeg G v = 3) (hva : G.Adj v a)
    {f : G.Dart} (hf : IsFlippableDart M f) (hfopp : faceOpp M f = v)
    {p : ℕ} (hp6 : 6 ≤ p) (ha_p : vdeg G a = p)
    (hf1 : vdeg G f.fst = p) (hf2 : vdeg G f.snd = p)
    (hz_p : vdeg G (faceOpp M f.symm) = p - 1)
    (hQ : endpointDegVec G f.edge -
      endpointDegVec (flipGraph M f) s(v, faceOpp M f.symm) =
        Finsupp.single p 1 - Finsupp.single 4 1)
    (hcov : ∀ u w : V, G.Adj u w → vdeg G u = p ∨ vdeg G w = p)
    (hmatch : ∀ g ∈ G.edgeSet, ∃ h ∈ (flipGraph M f).edgeSet,
      degCountVec (G.deleteEdges {g}) = degCountVec ((flipGraph M f).deleteEdges {h})) :
    False := by
  let H := flipGraph M f
  let z := faceOpp M f.symm
  have he' : s(v, z) ∈ H.edgeSet :=
    (flipGraph_adj_iff hf _ _).mpr (Or.inr (Or.inl ⟨hfopp.symm, rfl⟩))
  have hC : degCountVec (G.deleteEdges {f.edge}) = degCountVec (H.deleteEdges {s(v, z)}) := by
    rw [← hfopp, flipGraph_deleteEdges_newEdge hf]
  obtain ⟨h, hh, hgh⟩ := hmatch s(v, a) (G.mem_edgeSet.mpr hva)
  have hres := residual_eq_of_degCountVec_eq f.edge_mem he' hC (G.mem_edgeSet.mpr hva) hh hgh
  rw [hQ, endpointDegVec_mk_of_ne G hva.ne, hv, ha_p] at hres
  have hH_end : endpointDegVec H h = Finsupp.single 3 1 + Finsupp.single 4 1 := by
    have hsub : endpointDegVec H h =
        (Finsupp.single 3 (1 : ℤ) + Finsupp.single p 1) -
          (Finsupp.single p 1 - Finsupp.single 4 1) := by
      rw [← hres]
      abel
    rw [hsub]
    abel
  induction h using Sym2.ind with | _ x y =>
  have hxy : H.Adj x y := H.mem_edgeSet.mp hh
  rw [endpointDegVec_mk_of_ne H hxy.ne] at hH_end
  have h34 : ∃ u w : V, H.Adj u w ∧ vdeg H u = 3 ∧ vdeg H w = 4 := by
    rcases single_add_single_eq_single_add_single_iff.mp hH_end with ⟨hx3, hy4⟩ | ⟨hx4, hy3⟩
    · exact ⟨x, y, hxy, hx3, hy4⟩
    · exact ⟨y, x, hxy.symm, hy3, hx4⟩
  obtain ⟨u, w, huw, hu3, hw4⟩ := h34
  have hu_ne1 : u ≠ f.fst := fun hEq ↦ by
    have hdeg := vdeg_flipGraph_fst hG hM hf
    rw [hf1] at hdeg
    rw [← hEq, hu3] at hdeg
    omega
  have hu_ne2 : u ≠ f.snd := fun hEq ↦ by
    have hdeg := vdeg_flipGraph_snd hG hM hf
    rw [hf2] at hdeg
    rw [← hEq, hu3] at hdeg
    omega
  have hu_ne3 : u ≠ faceOpp M f := fun hEq ↦ by
    have hdeg := vdeg_flipGraph_faceOpp hG hM hf
    rw [hfopp, hv] at hdeg
    rw [← hfopp, ← hEq, hu3] at hdeg
    omega
  have hu_ne4 : u ≠ faceOpp M f.symm := fun hEq ↦ by
    have hdeg := vdeg_flipGraph_faceOpp_symm hG hM hf
    rw [hz_p] at hdeg
    rw [← hEq, hu3] at hdeg
    omega
  have hu_G : vdeg G u = 3 := (vdeg_flipGraph_of_ne hf hu_ne1 hu_ne2 hu_ne3 hu_ne4).symm.trans hu3
  have huw_G : G.Adj u w := by
    rcases (flipGraph_adj_iff hf u w).mp huw with ⟨hadj, _⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩
    · exact hadj
    · exact absurd hEq hu_ne3
    · exact absurd hEq hu_ne4
  have hw_p : vdeg G w = p := by
    rcases hcov u w huw_G with hu' | hw'
    · omega
    · exact hw'
  have hlb := sub_one_le_vdeg_flipGraph hG hM hf w
  rw [hw_p, hw4] at hlb
  omega

/-- **The cubic case (subdeck witness form)**: every finite maximal planar
graph containing a vertex of degree `3` (`vdeg G v = 3`) admits a selected subdeck of size at most
`2` that identifies `G` within the class of maximal planar graphs. -/
theorem exists_subdeck_card_le_two_of_exists_vdeg_eq_three [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) (hcubic : ∃ v : V, vdeg G v = 3) :
    ∃ S : Multiset UnlabeledGraph, S.card ≤ 2 ∧ IdentifiesWithinM G S := by
  by_cases hle5 : Nat.card V ≤ 5
  · have h1 := cernM_eq_one_of_card_le_five hG hle5
    obtain ⟨X, _, hSid⟩ := cernM_eq_one_iff.mp h1
    exact ⟨{X}, by simp, hSid⟩
  have hV6 : 6 ≤ Nat.card V := by omega
  have hV5 : 5 ≤ Nat.card V := by omega
  have hV4 : 4 ≤ Nat.card V := by omega
  by_contra hno
  obtain ⟨v, hv⟩ := hcubic
  obtain ⟨M, hM⟩ := exists_spherical_rotationMap_of_isMaximalPlanarGraph hG
  obtain ⟨d₀, hd₀⟩ := exists_dart_fst_eq (G := G) (v := v) (by omega)
  have hv₀ : vdeg G d₀.fst = 3 := hd₀ ▸ hv
  let a := linkVert M d₀ 0
  let b := linkVert M d₀ 1
  let c := linkVert M d₀ 2
  have hva : G.Adj v a := hd₀ ▸ adj_linkVert M d₀ 0
  have hvb : G.Adj v b := hd₀ ▸ adj_linkVert M d₀ 1
  have hvc : G.Adj v c := hd₀ ▸ adj_linkVert M d₀ 2
  have hab : G.Adj a b := adj_linkVert_add_one hG hM d₀ 0
  have hbc : G.Adj b c := adj_linkVert_add_one hG hM d₀ 1
  have hca : G.Adj c a := by
    have h := adj_linkVert_add_one hG hM d₀ 2
    rwa [show (2 : ℤ) + 1 = 3 by norm_num, linkVert_cubic_three M hv₀] at h
  -- The three boundary darts surrounding `v`: `e_ac = (a, c)`, `e_ba = (b, a)`, `e_cb = (c, b)`.
  let e_ac := M.facePerm (linkDart M d₀ 0)
  let e_ba := M.facePerm (linkDart M d₀ 1)
  let e_cb := M.facePerm (linkDart M d₀ 2)
  have h0_fst : (linkDart M d₀ 0).fst = v := (linkDart_fst M d₀ 0).trans hd₀
  have h1_fst : (linkDart M d₀ 1).fst = v := (linkDart_fst M d₀ 1).trans hd₀
  have h2_fst : (linkDart M d₀ 2).fst = v := (linkDart_fst M d₀ 2).trans hd₀
  have hfl_ac := isFlippableDart_boundary_of_vdeg_eq_three hG hV5 hM (d₀ := linkDart M d₀ 0)
    (h0_fst.symm ▸ hv)
  have hfl_ba := isFlippableDart_boundary_of_vdeg_eq_three hG hV5 hM (d₀ := linkDart M d₀ 1)
    (h1_fst.symm ▸ hv)
  have hfl_cb := isFlippableDart_boundary_of_vdeg_eq_three hG hV5 hM (d₀ := linkDart M d₀ 2)
    (h2_fst.symm ▸ hv)
  have he_ac_fst : e_ac.fst = a := by
    rw [M.fst_facePerm, ← linkVert_def]
  have he_ac_snd : e_ac.snd = c := by
    rw [← faceOpp_apply, faceOpp_linkDart hG hM d₀ 0, zero_sub]
    exact linkVert_cubic_neg_one M hv₀
  have he_ac_opp : faceOpp M e_ac = v := hfl_ac.2.2.1.trans h0_fst
  have he_ac_fl : IsFlippableDart M e_ac := hfl_ac.2.2.2
  have he_ba_fst : e_ba.fst = b := by
    rw [M.fst_facePerm, ← linkVert_def]
  have he_ba_snd : e_ba.snd = a := by
    rw [← faceOpp_apply, faceOpp_linkDart hG hM d₀ 1]
    norm_num
    rfl
  have he_ba_opp : faceOpp M e_ba = v := hfl_ba.2.2.1.trans h1_fst
  have he_ba_fl : IsFlippableDart M e_ba := hfl_ba.2.2.2
  have he_cb_fst : e_cb.fst = c := by
    rw [M.fst_facePerm, ← linkVert_def]
  have he_cb_snd : e_cb.snd = b := by
    rw [← faceOpp_apply, faceOpp_linkDart hG hM d₀ 2]
    norm_num
    rfl
  have he_cb_opp : faceOpp M e_cb = v := hfl_cb.2.2.1.trans h2_fst
  have he_cb_fl : IsFlippableDart M e_cb := hfl_cb.2.2.2
  -- All-card matching and mass ≠ 2 for each of the three boundary flips.
  have hm_ac := all_edgeCards_match_of_not_exists_subdeck hG hM he_ac_fl hno
  have hm_ba := all_edgeCards_match_of_not_exists_subdeck hG hM he_ba_fl hno
  have hm_cb := all_edgeCards_match_of_not_exists_subdeck hG hM he_cb_fl hno
  have hr2_ac := totalMass_posPart_ne_two_of_cubic hG hV6 hv hab hbc hca he_ac_fl hm_ac
  have hr2_ba := totalMass_posPart_ne_two_of_cubic hG hV6 hv hab hbc hca he_ba_fl hm_ba
  have hr2_cb := totalMass_posPart_ne_two_of_cubic hG hV6 hv hab hbc hca he_cb_fl hm_cb
  -- Helper to extract the mass-0 or mass-1 outcome for a boundary dart `f`.
  have hcases_f : ∀ {f : G.Dart} (hf : IsFlippableDart M f) (hfopp : faceOpp M f = v)
      (hmatch : ∀ g ∈ G.edgeSet, ∃ h ∈ (flipGraph M f).edgeSet,
        degCountVec (G.deleteEdges {g}) = degCountVec ((flipGraph M f).deleteEdges {h}))
      (hne2 : totalMass (finsuppPosPart
        (endpointDegVec G f.edge -
          endpointDegVec (flipGraph M f) s(faceOpp M f, faceOpp M f.symm))) ≠ 2),
      (vdeg G f.fst = 4 ∨ vdeg G f.snd = 4) ∨
        ∃ p : ℕ, ∀ u w : V, G.Adj u w → vdeg G u = p ∨ vdeg G w = p := by
    intro f hf hfopp hmatch hne2
    let H := flipGraph M f
    let e' : Sym2 V := s(faceOpp M f, faceOpp M f.symm)
    have he' : e' ∈ H.edgeSet := (flipGraph_adj_iff hf _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have hC : degCountVec (G.deleteEdges {f.edge}) = degCountVec (H.deleteEdges {e'}) := by
      rw [flipGraph_deleteEdges_newEdge hf]
    have hmass := (residual_posPart_negPart_mass f.edge_mem he').2
    rcases hmass with hr0 | hr1 | hr2
    · left
      have hQ0 := (residual_dichotomy f.edge_mem he' hC hmatch).2.2 hr0
      rw [show e' = s(v, faceOpp M f.symm) from by rw [← hfopp]] at hQ0
      rw [residual_boundary_eq hG hM hf hv hfopp, sub_eq_zero] at hQ0
      rcases single_add_single_eq_single_add_single_iff.mp hQ0 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
    · right
      obtain ⟨p, _, hcov⟩ := (residual_dichotomy f.edge_mem he' hC hmatch).2.1 hr1
      exact ⟨p, hcov⟩
    · exact absurd hr2 hne2
  -- Eliminate the case where all three boundary edges have residual mass `0`, obtaining a degree
  -- class `p` covering every edge of `G`.
  have hcov_ex : ∃ p : ℕ, ∀ u w : V, G.Adj u w → vdeg G u = p ∨ vdeg G w = p := by
    rcases hcases_f he_ac_fl he_ac_opp hm_ac hr2_ac with h4_ac | hex
    · rcases hcases_f he_ba_fl he_ba_opp hm_ba hr2_ba with h4_ba | hex
      · rcases hcases_f he_cb_fl he_cb_opp hm_cb hr2_cb with h4_cb | hex
        · rw [he_ac_fst, he_ac_snd] at h4_ac
          rw [he_ba_fst, he_ba_snd] at h4_ba
          rw [he_cb_fst, he_cb_snd] at h4_cb
          exfalso
          rcases h4_ac with ha4 | hc4
          · rcases h4_cb with hc4' | hb4
            · have := card_eq_five_of_adj_four_neighbors hG hv hva hvc hca.symm ha4 hc4'
              omega
            · have := card_eq_five_of_adj_four_neighbors hG hv hva hvb hab ha4 hb4
              omega
          · rcases h4_ba with hb4 | ha4
            · have := card_eq_five_of_adj_four_neighbors hG hv hvb hvc hbc hb4 hc4
              omega
            · have := card_eq_five_of_adj_four_neighbors hG hv hva hvc hca.symm ha4 hc4
              omega
        · exact hex
      · exact hex
    · exact hex
  obtain ⟨p, hcov⟩ := hcov_ex
  -- `p ≠ 3` (since cubic vertices are independent and `a, b` are adjacent neighbors of `v`).
  have hp_ne3 : p ≠ 3 := by
    rintro rfl
    rcases hcov a b hab with ha3 | hb3
    · exact not_adj_of_vdeg_eq_three_of_five_le hG hV5 hv ha3 hva
    · exact not_adj_of_vdeg_eq_three_of_five_le hG hV5 hv hb3 hvb
  -- Since `vdeg G v = 3 ≠ p`, all three neighbors `a, b, c` have degree `p`.
  have ha_p : vdeg G a = p := (hcov v a hva).resolve_left (by omega)
  have hb_p : vdeg G b = p := (hcov v b hvb).resolve_left (by omega)
  have hc_p : vdeg G c = p := (hcov v c hvc).resolve_left (by omega)
  -- `p ≠ 4` (otherwise `a, b` are adjacent cubic vertices in `G - v`, forcing `n = 5`).
  have hp_ne4 : p ≠ 4 := by
    rintro rfl
    have := card_eq_five_of_adj_four_neighbors hG hv hva hvb hab ha_p hb_p
    omega
  have hp5 : 5 ≤ p := by
    have h3 : 3 ≤ vdeg G a := by
      rw [vdeg_eq_ncard_neighborSet]
      exact three_le_ncard_neighborSet_of_isMaximalPlanarGraph hV4 hG a
    omega
  -- Equation `(E.5)`: `vdeg G z_f = p - 1` and `Q_f = ε_p - ε_4` for `e_ac` and `e_ba`.
  obtain ⟨hz_ac, _⟩ := vdeg_faceOpp_symm_and_residual_of_uniform hG hM he_ac_fl hv he_ac_opp hp5
    (he_ac_fst.symm ▸ ha_p) (he_ac_snd.symm ▸ hc_p) hr2_ac
  obtain ⟨hz_ba, hQ_ba⟩ := vdeg_faceOpp_symm_and_residual_of_uniform hG hM he_ba_fl hv he_ba_opp hp5
    (he_ba_fst.symm ▸ hb_p) (he_ba_snd.symm ▸ ha_p) hr2_ba
  -- Split between `p = 5` and `p ≥ 6`.
  by_cases hp_eq5 : p = 5
  · subst hp_eq5
    exact not_vdeg_eq_five_cubic_case hG hM ha_p hz_ac hz_ba hcov
  · exact not_six_le_p_cubic_case hG hM hv hva he_ba_fl he_ba_opp (by omega) ha_p
      (he_ba_fst.symm ▸ hb_p) (he_ba_snd.symm ▸ ha_p) hz_ba hQ_ba hcov hm_ba

/-- **The cubic case**: every finite maximal planar graph containing a
vertex of degree `3` (`vdeg G v = 3`) has class edge-reconstruction number at most `2`. -/
theorem cernM_le_two_of_exists_vdeg_eq_three [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) (hcubic : ∃ v : V, vdeg G v = 3) :
    cernM G ≤ 2 :=
  cernM_le_two_of_exists_subdeck (exists_subdeck_card_le_two_of_exists_vdeg_eq_three hG hcubic)

/-- Degree-based form of  for `[Fintype V] [DecidableRel G.Adj]`: every
maximal planar graph containing a vertex of degree `3` satisfies `cernM G ≤ 2`. -/
theorem cernM_le_two_of_exists_cubic [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsMaximalPlanarGraph) (hcubic : ∃ v : V, G.degree v = 3) :
    cernM G ≤ 2 := by
  obtain ⟨v, hv⟩ := hcubic
  exact cernM_le_two_of_exists_vdeg_eq_three hG ⟨v, (vdeg_eq_degree G v).trans hv⟩

end CubicReconstruction

end Papers.arxiv_2609_02389
