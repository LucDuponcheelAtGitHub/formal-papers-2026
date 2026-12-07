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

public import Papers.arxiv_2609_02389.TriangulationFaces

/-!
# Diagonal Flips, Edge-Deleted Quadrilateral Faces, and Flip Maximal Planarity

This module formalizes diagonal flips on spherical rotation maps of maximal planar graphs
(`arXiv:2609.02389v1`, under standard Lean axioms):

* `IsFlippableDart M d`: the two facial opposite vertices `x = faceOpp M d` and
  `y = faceOpp M d.symm` are distinct and nonadjacent in `G`.
* `flipGraph M d`: the diagonal flip `G - d.edge + xy` (`paAddEdge (G.deleteEdges {d.edge}) x y`).
* Complete facial analysis of `deleteEdgeMap M d.adj`: deleting any edge `d.edge` from a spherical
  triangulation `M` on `4 ≤ |V|` vertices replaces the two facial triangles containing `d` by a
  single length-`4` cycle `(v → x → u → y → v)` while preserving every other length-`3` face cycle
  (`minimalPeriod_deleteEdgeMap_facePerm_quad`, `minimalPeriod_deleteEdgeMap_facePerm_not_mem`).
* Connectivity of `G.deleteEdges {d.edge}` and maximal planarity of `flipGraph M d`
  (`isMaximalPlanarGraph_flipGraph`), via `SimpleGraph.RotationMap.IsSpherical.addFaceEdge`.

## Main declarations

* `Papers.arxiv_2609_02389.IsFlippableDart`,
  `Papers.arxiv_2609_02389.flipGraph`
* `Papers.arxiv_2609_02389.connected_deleteEdges_of_isMaximalPlanarGraph`
* `Papers.arxiv_2609_02389.quadDartOne`, `Papers.arxiv_2609_02389.quadDartTwo`,
  `Papers.arxiv_2609_02389.quadDartThree`, `Papers.arxiv_2609_02389.quadDartFour`
* `Papers.arxiv_2609_02389.minimalPeriod_deleteEdgeMap_facePerm_quad`,
  `Papers.arxiv_2609_02389.minimalPeriod_deleteEdgeMap_facePerm_not_mem`
* `Papers.arxiv_2609_02389.flipRotationMap`,
  `Papers.arxiv_2609_02389.isSpherical_flipRotationMap`,
  `Papers.arxiv_2609_02389.isMaximalPlanarGraph_flipGraph`

## Source correspondence

Formalizes Section 3 and the flip-mate maximal-planarity and facial
length-`4`/length-`3` characterization used in , ,
, , and  of
`maximal_planar_edge_reconstruction_v2.tex` (`arXiv:2609.02389v1`).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2609_02389

open Equiv Equiv.Perm SimpleGraph TauCeti

universe u v

section FlipDefs

variable {V : Type u} {W : Type v}

/-- A dart `d` of `G` is *flippable* with respect to `M` when its two facial opposites
`faceOpp M d` and `faceOpp M d.symm` are distinct and nonadjacent in `G`. -/
def IsFlippableDart {G : SimpleGraph V} (M : RotationMap G) (d : G.Dart) : Prop :=
  faceOpp M d ≠ faceOpp M d.symm ∧ ¬ G.Adj (faceOpp M d) (faceOpp M d.symm)

theorem isFlippableDart_def {G : SimpleGraph V} (M : RotationMap G) (d : G.Dart) :
    IsFlippableDart M d =
      (faceOpp M d ≠ faceOpp M d.symm ∧ ¬ G.Adj (faceOpp M d) (faceOpp M d.symm)) :=
  rfl

@[simp, grind =]
theorem isFlippableDart_iff {G : SimpleGraph V} (M : RotationMap G) (d : G.Dart) :
    IsFlippableDart M d ↔
      faceOpp M d ≠ faceOpp M d.symm ∧ ¬ G.Adj (faceOpp M d) (faceOpp M d.symm) :=
  Iff.rfl

/-- The two facial opposites of a flippable dart are distinct. -/
theorem IsFlippableDart.ne {G : SimpleGraph V} {M : RotationMap G} {d : G.Dart}
    (h : IsFlippableDart M d) : faceOpp M d ≠ faceOpp M d.symm :=
  h.1

/-- The two facial opposites of a flippable dart are nonadjacent in `G`. -/
theorem IsFlippableDart.not_adj {G : SimpleGraph V} {M : RotationMap G} {d : G.Dart}
    (h : IsFlippableDart M d) : ¬ G.Adj (faceOpp M d) (faceOpp M d.symm) :=
  h.2

/-- Flippability is invariant under reversing the orientation of the dart. -/
theorem IsFlippableDart.symm {G : SimpleGraph V} {M : RotationMap G} {d : G.Dart}
    (h : IsFlippableDart M d) : IsFlippableDart M d.symm := by
  rw [isFlippableDart_iff, Dart.symm_symm]
  exact ⟨h.1.symm, fun hadj ↦ h.2 hadj.symm⟩

/-- Reversing a dart preserves flippability in both directions. -/
theorem isFlippableDart_symm_iff {G : SimpleGraph V} (M : RotationMap G) (d : G.Dart) :
    IsFlippableDart M d.symm ↔ IsFlippableDart M d :=
  ⟨fun h ↦ by simpa using h.symm, IsFlippableDart.symm⟩

/-- On a maximal planar graph with at least `4` vertices, `d` is flippable iff its two facial
opposites are nonadjacent in `G`. -/
theorem isFlippableDart_iff_not_adj [Finite V] {G : SimpleGraph V} (hV : 4 ≤ Nat.card V)
    (hG : G.IsMaximalPlanarGraph) {M : RotationMap G} (hM : M.IsSpherical) (d : G.Dart) :
    IsFlippableDart M d ↔ ¬ G.Adj (faceOpp M d) (faceOpp M d.symm) :=
  ⟨IsFlippableDart.not_adj, fun h ↦ ⟨faceOpp_ne_faceOpp_symm hV hG hM d, h⟩⟩

/-- Any maximal planar graph admitting a flippable dart has at least `4` vertices. -/
theorem IsFlippableDart.four_le_natCard [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) {M : RotationMap G} {d : G.Dart}
    (hf : IsFlippableDart M d) : 4 ≤ Nat.card V := by
  by_contra hlt
  have h3 : Nat.card V = 3 := by have := hG.1; omega
  obtain ⟨e⟩ := iso_completeGraph_fin_three_of_card_three h3 hG
  have hne : e (faceOpp M d) ≠ e (faceOpp M d.symm) := e.injective.ne hf.1
  exact hf.2 (e.map_rel_iff.mp hne)

/-- Flippability is preserved under graph isomorphism. -/
theorem IsFlippableDart.mapIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {M : RotationMap G} {d : G.Dart} (hf : IsFlippableDart M d) :
    IsFlippableDart (M.mapIso e) (RotationMap.isoDartEquiv e d) := by
  have hsymm : (RotationMap.isoDartEquiv e d).symm = RotationMap.isoDartEquiv e d.symm := by
    apply Dart.ext; rfl
  rw [isFlippableDart_iff, hsymm, faceOpp_mapIso, faceOpp_mapIso]
  exact ⟨e.injective.ne hf.1, fun hadj ↦ hf.2 (e.map_rel_iff.mp hadj)⟩

/-- The diagonal flip `G^e = G - d.edge + s(faceOpp M d, faceOpp M d.symm)`. -/
def flipGraph {G : SimpleGraph V} (M : RotationMap G) (d : G.Dart) : SimpleGraph V :=
  paAddEdge (G.deleteEdges {d.edge}) (faceOpp M d) (faceOpp M d.symm)

theorem flipGraph_def {G : SimpleGraph V} (M : RotationMap G) (d : G.Dart) :
    flipGraph M d = paAddEdge (G.deleteEdges {d.edge}) (faceOpp M d) (faceOpp M d.symm) :=
  rfl

/-- Adjacency in `flipGraph M d`. -/
theorem flipGraph_adj_iff {G : SimpleGraph V} {M : RotationMap G} {d : G.Dart}
    (hf : IsFlippableDart M d) (a b : V) :
    (flipGraph M d).Adj a b ↔
      (G.Adj a b ∧ s(a, b) ≠ d.edge) ∨
        (a = faceOpp M d ∧ b = faceOpp M d.symm) ∨
        (a = faceOpp M d.symm ∧ b = faceOpp M d) := by
  rw [flipGraph_def, paAddEdge_adj_iff hf.1, SimpleGraph.deleteEdges_adj,
    Set.mem_singleton_iff]

/-- Flipping `d` and `d.symm` yields the same graph. -/
@[simp]
theorem flipGraph_symm {G : SimpleGraph V} (M : RotationMap G) (d : G.Dart) :
    flipGraph M d.symm = flipGraph M d := by
  rw [flipGraph_def, flipGraph_def, Dart.symm_symm, Dart.edge_symm]
  by_cases hne : faceOpp M d = faceOpp M d.symm
  · rw [hne]
  · ext a b
    rw [paAddEdge_adj_iff (Ne.symm hne), paAddEdge_adj_iff hne]
    tauto

/-- Deleting the new diagonal `s(faceOpp M d, faceOpp M d.symm)` from `flipGraph M d` recovers
`G.deleteEdges {d.edge}`. -/
theorem flipGraph_deleteEdges_newEdge {G : SimpleGraph V} {M : RotationMap G} {d : G.Dart}
    (hf : IsFlippableDart M d) :
    (flipGraph M d).deleteEdges {s(faceOpp M d, faceOpp M d.symm)} =
      G.deleteEdges {d.edge} := by
  ext a b
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, flipGraph_adj_iff hf,
    SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
  constructor
  · rintro ⟨(⟨hab, hne⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hnew⟩
    · exact ⟨hab, hne⟩
    · exact (hnew rfl).elim
    · exact (hnew Sym2.eq_swap).elim
  · rintro ⟨hab, hne⟩
    refine ⟨Or.inl ⟨hab, hne⟩, fun heq ↦ hf.2 ?_⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab
    · exact hab.symm

/-- `flipGraph M d` has the same number of edges as `G`. -/
theorem edgeSet_ncard_flipGraph [Finite V] {G : SimpleGraph V} {M : RotationMap G} {d : G.Dart}
    (hf : IsFlippableDart M d) :
    (flipGraph M d).edgeSet.ncard = G.edgeSet.ncard := by
  classical
  let C := G.deleteEdges {d.edge}
  have hC_G : C.edgeSet = G.edgeSet \ {d.edge} := G.edgeSet_deleteEdges {d.edge}
  have hed : d.edge ∈ G.edgeSet := d.edge_mem
  have hC_ncard : C.edgeSet.ncard + 1 = G.edgeSet.ncard := by
    rw [hC_G]
    exact Set.ncard_sdiff_singleton_add_one hed (Set.toFinite G.edgeSet)
  have hnot : s(faceOpp M d, faceOpp M d.symm) ∉ C.edgeSet := by
    rw [C.mem_edgeSet, SimpleGraph.deleteEdges_adj]
    exact fun h ↦ hf.2 h.1
  have hflip_C : (flipGraph M d).edgeSet = insert s(faceOpp M d, faceOpp M d.symm) C.edgeSet := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [SimpleGraph.mem_edgeSet, flipGraph_adj_iff hf, Set.mem_insert_iff, Sym2.eq_iff,
      C, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    constructor
    · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inr h
      · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
    · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inl h
  rw [hflip_C, Set.ncard_insert_of_notMem hnot (Set.toFinite C.edgeSet)]
  omega

/-- `flipGraph` commutes with graph isomorphisms. -/
theorem flipGraph_mapIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {M : RotationMap G} {d : G.Dart} (hf : IsFlippableDart M d) :
    Nonempty (flipGraph M d ≃g flipGraph (M.mapIso e) (RotationMap.isoDartEquiv e d)) := by
  let d' := RotationMap.isoDartEquiv e d
  have hf' : IsFlippableDart (M.mapIso e) d' := hf.mapIso e
  have hsymm : d'.symm = RotationMap.isoDartEquiv e d.symm := by apply Dart.ext; rfl
  refine ⟨⟨e.toEquiv, fun {a b} ↦ ?_⟩⟩
  change (flipGraph (M.mapIso e) d').Adj (e a) (e b) ↔ (flipGraph M d).Adj a b
  rw [flipGraph_adj_iff hf, flipGraph_adj_iff hf', hsymm, faceOpp_mapIso, faceOpp_mapIso]
  have he_edge : s(e a, e b) = d'.edge ↔ s(a, b) = d.edge := by
    change s(e a, e b) = s(e d.fst, e d.snd) ↔ s(a, b) = s(d.fst, d.snd)
    have hmap : s(e a, e b) = Sym2.map e s(a, b) := rfl
    have hmap' : s(e d.fst, e d.snd) = Sym2.map e s(d.fst, d.snd) := rfl
    rw [hmap, hmap', (Sym2.map.injective e.injective).eq_iff]
  simp only [e.map_rel_iff, e.injective.eq_iff, ne_eq, he_edge]

end FlipDefs

section EdgeDeletedFaces

variable {V : Type u}

private lemma four_vertices_distinct [Finite V] {G : SimpleGraph V} (hV : 4 ≤ Nat.card V)
    (hG : G.IsMaximalPlanarGraph) {M : RotationMap G} (hM : M.IsSpherical) (d : G.Dart) :
    d.fst ≠ d.snd ∧ d.fst ≠ faceOpp M d ∧ d.fst ≠ faceOpp M d.symm ∧
      d.snd ≠ faceOpp M d ∧ d.snd ≠ faceOpp M d.symm ∧
      faceOpp M d ≠ faceOpp M d.symm :=
  ⟨d.adj.ne, (faceOpp_ne_fst hG hM d).symm, (faceOpp_ne_snd M d.symm).symm,
    (faceOpp_ne_snd M d).symm, (faceOpp_ne_fst hG hM d.symm).symm,
    faceOpp_ne_faceOpp_symm hV hG hM d⟩

/-- First dart `(v, faceOpp M d)` of the opened quadrilateral in `G.deleteEdges {s(d.fst, d.snd)}`.
-/
def quadDartOne [Finite V] {G : SimpleGraph V} (hG : G.IsMaximalPlanarGraph)
    {M : RotationMap G} (hM : M.IsSpherical) (d : G.Dart) :
    (G.deleteEdges {s(d.fst, d.snd)}).Dart :=
  ⟨(d.snd, faceOpp M d), SimpleGraph.deleteEdges_adj.mpr ⟨faceOpp_adj_snd M d, fun hmem ↦ by
    rw [Set.mem_singleton_iff] at hmem
    change s(d.snd, faceOpp M d) = s(d.fst, d.snd) at hmem
    rw [Sym2.eq_iff] at hmem
    rcases hmem with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact d.adj.ne h1.symm
    · exact faceOpp_ne_fst hG hM d h2⟩⟩

/-- Second dart `(faceOpp M d, u)` of the opened quadrilateral in
`G.deleteEdges {s(d.fst, d.snd)}`. -/
def quadDartTwo [Finite V] {G : SimpleGraph V} (hG : G.IsMaximalPlanarGraph)
    {M : RotationMap G} (hM : M.IsSpherical) (d : G.Dart) :
    (G.deleteEdges {s(d.fst, d.snd)}).Dart :=
  ⟨(faceOpp M d, d.fst), SimpleGraph.deleteEdges_adj.mpr ⟨faceOpp_adj_fst hG hM d, fun hmem ↦ by
    rw [Set.mem_singleton_iff] at hmem
    change s(faceOpp M d, d.fst) = s(d.fst, d.snd) at hmem
    rw [Sym2.eq_iff] at hmem
    rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact faceOpp_ne_fst hG hM d h1
    · exact faceOpp_ne_snd M d h1⟩⟩

/-- Third dart `(u, faceOpp M d.symm)` of the opened quadrilateral in
`G.deleteEdges {s(d.fst, d.snd)}`. -/
def quadDartThree [Finite V] {G : SimpleGraph V} (hG : G.IsMaximalPlanarGraph)
    {M : RotationMap G} (hM : M.IsSpherical) (d : G.Dart) :
    (G.deleteEdges {s(d.fst, d.snd)}).Dart :=
  ⟨(d.fst, faceOpp M d.symm),
    SimpleGraph.deleteEdges_adj.mpr ⟨faceOpp_adj_snd M d.symm, fun hmem ↦ by
      rw [Set.mem_singleton_iff] at hmem
      change s(d.fst, faceOpp M d.symm) = s(d.fst, d.snd) at hmem
      rw [Sym2.eq_iff] at hmem
      rcases hmem with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact faceOpp_ne_fst hG hM d.symm h2
      · exact d.adj.ne h1⟩⟩

/-- Fourth dart `(faceOpp M d.symm, v)` of the opened quadrilateral in
`G.deleteEdges {s(d.fst, d.snd)}`. -/
def quadDartFour [Finite V] {G : SimpleGraph V} (hG : G.IsMaximalPlanarGraph)
    {M : RotationMap G} (hM : M.IsSpherical) (d : G.Dart) :
    (G.deleteEdges {s(d.fst, d.snd)}).Dart :=
  ⟨(faceOpp M d.symm, d.snd),
    SimpleGraph.deleteEdges_adj.mpr ⟨faceOpp_adj_fst hG hM d.symm, fun hmem ↦ by
      rw [Set.mem_singleton_iff] at hmem
      change s(faceOpp M d.symm, d.snd) = s(d.fst, d.snd) at hmem
      rw [Sym2.eq_iff] at hmem
      rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact faceOpp_ne_snd M d.symm h1
      · exact faceOpp_ne_fst hG hM d.symm h1⟩⟩

@[simp]
theorem quadDartOne_fst [Finite V] {G : SimpleGraph V} (hG : G.IsMaximalPlanarGraph)
    {M : RotationMap G} (hM : M.IsSpherical) (d : G.Dart) :
    (quadDartOne hG hM d).fst = d.snd :=
  rfl

@[simp]
theorem quadDartOne_snd [Finite V] {G : SimpleGraph V} (hG : G.IsMaximalPlanarGraph)
    {M : RotationMap G} (hM : M.IsSpherical) (d : G.Dart) :
    (quadDartOne hG hM d).snd = faceOpp M d :=
  rfl

@[simp]
theorem quadDartTwo_fst [Finite V] {G : SimpleGraph V} (hG : G.IsMaximalPlanarGraph)
    {M : RotationMap G} (hM : M.IsSpherical) (d : G.Dart) :
    (quadDartTwo hG hM d).fst = faceOpp M d :=
  rfl

@[simp]
theorem quadDartTwo_snd [Finite V] {G : SimpleGraph V} (hG : G.IsMaximalPlanarGraph)
    {M : RotationMap G} (hM : M.IsSpherical) (d : G.Dart) :
    (quadDartTwo hG hM d).snd = d.fst :=
  rfl

@[simp]
theorem quadDartThree_fst [Finite V] {G : SimpleGraph V} (hG : G.IsMaximalPlanarGraph)
    {M : RotationMap G} (hM : M.IsSpherical) (d : G.Dart) :
    (quadDartThree hG hM d).fst = d.fst :=
  rfl

@[simp]
theorem quadDartThree_snd [Finite V] {G : SimpleGraph V} (hG : G.IsMaximalPlanarGraph)
    {M : RotationMap G} (hM : M.IsSpherical) (d : G.Dart) :
    (quadDartThree hG hM d).snd = faceOpp M d.symm :=
  rfl

@[simp]
theorem quadDartFour_fst [Finite V] {G : SimpleGraph V} (hG : G.IsMaximalPlanarGraph)
    {M : RotationMap G} (hM : M.IsSpherical) (d : G.Dart) :
    (quadDartFour hG hM d).fst = faceOpp M d.symm :=
  rfl

@[simp]
theorem quadDartFour_snd [Finite V] {G : SimpleGraph V} (hG : G.IsMaximalPlanarGraph)
    {M : RotationMap G} (hM : M.IsSpherical) (d : G.Dart) :
    (quadDartFour hG hM d).snd = d.snd :=
  rfl

/-- Deleting any edge `d.edge` from a maximal planar graph on at least `4` vertices leaves a
connected graph. -/
theorem connected_deleteEdges_of_isMaximalPlanarGraph [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) {M : RotationMap G} (hM : M.IsSpherical) (d : G.Dart) :
    (G.deleteEdges {d.edge}).Connected := by
  let C := G.deleteEdges {d.edge}
  let x := faceOpp M d
  have hux : C.Adj d.fst x :=
    SimpleGraph.deleteEdges_adj.mpr ⟨(faceOpp_adj_fst hG hM d).symm, fun hmem ↦ by
      rw [Set.mem_singleton_iff] at hmem
      change s(d.fst, x) = s(d.fst, d.snd) at hmem
      rw [Sym2.eq_iff] at hmem
      rcases hmem with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact faceOpp_ne_snd M d h2
      · exact faceOpp_ne_fst hG hM d h2⟩
  have hxv : C.Adj x d.snd :=
    SimpleGraph.deleteEdges_adj.mpr ⟨(faceOpp_adj_snd M d).symm, fun hmem ↦ by
      rw [Set.mem_singleton_iff] at hmem
      change s(x, d.snd) = s(d.fst, d.snd) at hmem
      rw [Sym2.eq_iff] at hmem
      rcases hmem with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact faceOpp_ne_fst hG hM d h1
      · exact d.adj.ne h2.symm⟩
  have huv_reach : C.Reachable d.fst d.snd := hux.reachable.trans hxv.reachable
  have hadj_reach : ∀ {a b : V}, G.Adj a b → C.Reachable a b := by
    intro a b hab
    by_cases he : s(a, b) = d.edge
    · change s(a, b) = s(d.fst, d.snd) at he
      rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv_reach
      · exact huv_reach.symm
    · exact Adj.reachable (SimpleGraph.deleteEdges_adj.mpr ⟨hab, he⟩)
  have hconnG : G.Connected := connected_of_isMaximalPlanarGraph hG
  have _ : Nonempty V := ⟨d.fst⟩
  refine Connected.mk fun a b ↦ ?_
  obtain ⟨w⟩ := hconnG a b
  induction w with
  | nil => exact Reachable.refl _
  | cons hadj _ ih => exact (hadj_reach hadj).trans ih

private lemma deleteEdgeMap_facePerm_cases [Finite V] {G : SimpleGraph V}
    (hV : 4 ≤ Nat.card V) (hG : G.IsMaximalPlanarGraph) {M : RotationMap G}
    (hM : M.IsSpherical) (d : G.Dart) :
    let M_C := deleteEdgeMap M d.adj
    let ι := deleteEdgeDartIncl (G := G) d.fst d.snd
    let q₁ := quadDartOne hG hM d
    let q₂ := quadDartTwo hG hM d
    let q₃ := quadDartThree hG hM d
    let q₄ := quadDartFour hG hM d
    M_C.facePerm q₁ = q₂ ∧ M_C.facePerm q₂ = q₃ ∧ M_C.facePerm q₃ = q₄ ∧ M_C.facePerm q₄ = q₁ ∧
      ∀ w : (G.deleteEdges {s(d.fst, d.snd)}).Dart, w ≠ q₂ → w ≠ q₄ →
        ι (M_C.facePerm w) = M.facePerm (ι w) := by
  classical
  intro M_C ι q₁ q₂ q₃ q₄
  let d_uv : G.Dart := ⟨(d.fst, d.snd), d.adj⟩
  let d_vu : G.Dart := ⟨(d.snd, d.fst), d.adj.symm⟩
  have hd_eq : d = d_uv := Dart.ext _ _ rfl
  have hds_eq : d.symm = d_vu := Dart.ext _ _ rfl
  obtain ⟨huv, hux, huy, hvx, hvy, _⟩ := four_vertices_distinct hV hG hM d
  have hrot_uv : M.rot d_uv = ι q₃ := by
    apply Dart.ext; apply Prod.ext
    · rw [M.fst_rot]; rfl
    · rw [← hd_eq, ← faceOpp_symm_eq_rot_snd]; rfl
  have hrot_inv_uv : M.rot⁻¹ d_uv = (ι q₂).symm := by
    apply Dart.ext; apply Prod.ext
    · rw [M.fst_rot_inv]; rfl
    · rw [← hd_eq, ← faceOpp_eq_rot_inv_snd hG hM d]; rfl
  have hrot_vu : M.rot d_vu = ι q₁ := by
    apply Dart.ext; apply Prod.ext
    · rw [M.fst_rot]; rfl
    · rw [← hds_eq, ← faceOpp_symm_eq_rot_snd, Dart.symm_symm]; rfl
  have hrot_inv_vu : M.rot⁻¹ d_vu = (ι q₄).symm := by
    apply Dart.ext; apply Prod.ext
    · rw [M.fst_rot_inv]; rfl
    · rw [← hds_eq, ← faceOpp_eq_rot_inv_snd hG hM d.symm]; rfl
  let ρ₁ : Equiv.Perm G.Dart := Equiv.swap d_uv (M.rot d_uv) * M.rot
  let ρ₂ : Equiv.Perm G.Dart := Equiv.swap d_vu (ρ₁ d_vu) * ρ₁
  have hρ₁_vu : ρ₁ d_vu = ι q₁ := by
    change Equiv.swap d_uv (M.rot d_uv) (M.rot d_vu) = ι q₁
    have h1 : M.rot d_vu ≠ d_uv := fun h ↦
      huv (by have := congrArg (·.fst) h; rw [M.fst_rot] at this; exact this.symm)
    have h2 : M.rot d_vu ≠ M.rot d_uv := fun h ↦
      huv (by have := congrArg (·.fst) h; rw [M.fst_rot, M.fst_rot] at this; exact this.symm)
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2, hrot_vu]
  have hext := extendPerm_deleteEdgeMap_rot M d.adj
  have hι_inj := deleteEdgeDartIncl_injective (G := G) d.fst d.snd
  have hcompl := compl_range_deleteEdgeDartIncl d.adj
  have hduv_not : d_uv ∉ Set.range ι := by
    have : d_uv ∈ (Set.range ι)ᶜ := by rw [hcompl]; simp [d_uv]
    exact this
  have hdvu_not : d_vu ∉ Set.range ι := by
    have : d_vu ∈ (Set.range ι)ᶜ := by rw [hcompl]; simp [d_vu]
    exact this
  have hstep : ∀ w : (G.deleteEdges {s(d.fst, d.snd)}).Dart,
      ι (M_C.facePerm w) = ρ₂ (ι w.symm) := by
    intro w
    change ι (M_C.rot w.symm) = ρ₂ (ι w.symm)
    have h1 := Equiv.Perm.ext_iff.mp hext (ι w.symm)
    rw [extendPerm_apply_image] at h1
    exact h1
  have hother : ∀ w : (G.deleteEdges {s(d.fst, d.snd)}).Dart, w ≠ q₂ → w ≠ q₄ →
      ι (M_C.facePerm w) = M.facePerm (ι w) := by
    intro w hw2 hw4
    rw [hstep w]
    let z := ι w.symm
    have hz_ne_uv : z ≠ d_uv := fun h ↦ hduv_not ⟨w.symm, h⟩
    have hz_ne_vu : z ≠ d_vu := fun h ↦ hdvu_not ⟨w.symm, h⟩
    have hm_ne_uv : M.rot z ≠ d_uv := fun h ↦ hw2 <| hι_inj <| by
      apply Dart.symm_involutive.injective
      change z = (ι q₂).symm
      rw [← hrot_inv_uv]
      exact M.rot.injective (h.trans (Equiv.Perm.inv_def M.rot ▸ M.rot.apply_symm_apply d_uv).symm)
    have hm_ne_rot : M.rot z ≠ M.rot d_uv := fun h ↦ hz_ne_uv (M.rot.injective h)
    have hρ₁z : ρ₁ z = M.rot z := by
      change Equiv.swap d_uv (M.rot d_uv) (M.rot z) = M.rot z
      exact Equiv.swap_apply_of_ne_of_ne hm_ne_uv hm_ne_rot
    have hρ₂_ne_vu : ρ₁ z ≠ d_vu := fun h ↦ hw4 <| hι_inj <| by
      rw [hρ₁z] at h
      apply Dart.symm_involutive.injective
      change z = (ι q₄).symm
      rw [← hrot_inv_vu]
      exact M.rot.injective (h.trans (Equiv.Perm.inv_def M.rot ▸ M.rot.apply_symm_apply d_vu).symm)
    have hρ₂_ne_vu2 : ρ₁ z ≠ ρ₁ d_vu := fun h ↦ hz_ne_vu (ρ₁.injective h)
    change Equiv.swap d_vu (ρ₁ d_vu) (ρ₁ z) = M.facePerm (ι w)
    rw [Equiv.swap_apply_of_ne_of_ne hρ₂_ne_vu hρ₂_ne_vu2, hρ₁z]
    rfl
  have hq12 : M_C.facePerm q₁ = q₂ := by
    apply hι_inj
    change ι (M_C.facePerm q₁) = ι q₂
    have h12_ne : q₁ ≠ q₂ := fun h ↦ hvx (by exact congrArg (·.fst) h)
    have h14_ne : q₁ ≠ q₄ := fun h ↦ hvy (by exact congrArg (·.fst) h)
    rw [hother q₁ h12_ne h14_ne]
    apply Dart.ext; apply Prod.ext
    · rw [M.fst_facePerm]; rfl
    · change (M.facePerm (ι q₁)).snd = d.fst
      rw [← hrot_vu]
      have hfq : M.rot d_vu = M.facePerm d_uv := by
        rw [M.facePerm_apply]; rfl
      rw [hfq, ← hd_eq]
      exact facePerm_sq_snd hG hM d
  have hq23 : M_C.facePerm q₂ = q₃ := by
    apply hι_inj
    change ι (M_C.facePerm q₂) = ι q₃
    rw [hstep q₂]
    let z := ι q₂.symm
    have hm : M.rot z = d_uv := by
      change M.rot (ι q₂).symm = d_uv
      rw [← hrot_inv_uv]
      simp [Equiv.Perm.inv_def]
    have hρ₁z : ρ₁ z = ι q₃ := by
      change Equiv.swap d_uv (M.rot d_uv) (M.rot z) = ι q₃
      rw [hm, Equiv.swap_apply_left, hrot_uv]
    have h1 : ρ₁ z ≠ d_vu := fun h ↦ huv <| by
      have hf : d.fst = d.snd := congrArg (·.fst) (hρ₁z ▸ h)
      exact hf
    have h2 : ρ₁ z ≠ ρ₁ d_vu := fun h ↦ huv <| by
      have hf : d.fst = d.snd := congrArg (·.fst) (hρ₁z ▸ hρ₁_vu ▸ h)
      exact hf
    change Equiv.swap d_vu (ρ₁ d_vu) (ρ₁ z) = ι q₃
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2, hρ₁z]
  have hq34 : M_C.facePerm q₃ = q₄ := by
    apply hι_inj
    change ι (M_C.facePerm q₃) = ι q₄
    have h32_ne : q₃ ≠ q₂ := fun h ↦ hux (by exact congrArg (·.fst) h)
    have h34_ne : q₃ ≠ q₄ := fun h ↦ huy (by exact congrArg (·.fst) h)
    rw [hother q₃ h32_ne h34_ne]
    apply Dart.ext; apply Prod.ext
    · rw [M.fst_facePerm]; rfl
    · change (M.facePerm (ι q₃)).snd = d.snd
      rw [← hrot_uv]
      have hfq : M.rot d_uv = M.facePerm d.symm := by
        rw [M.facePerm_apply, Dart.symm_symm]
      rw [hfq]
      exact facePerm_sq_snd hG hM d.symm
  have hq41 : M_C.facePerm q₄ = q₁ := by
    apply hι_inj
    change ι (M_C.facePerm q₄) = ι q₁
    rw [hstep q₄]
    let z := ι q₄.symm
    have hm : M.rot z = d_vu := by
      change M.rot (ι q₄).symm = d_vu
      rw [← hrot_inv_vu]
      simp [Equiv.Perm.inv_def]
    have h2 : M.rot z ≠ d_uv := fun h ↦ huv <| by
      have hf : d.snd = d.fst := congrArg (·.fst) (hm ▸ h)
      exact hf.symm
    have h3 : M.rot z ≠ M.rot d_uv := fun h ↦ huv <| by
      have hf : d.snd = d.fst := congrArg (·.fst) (hm ▸ hrot_uv ▸ h)
      exact hf.symm
    have hρ₁z : ρ₁ z = d_vu := by
      change Equiv.swap d_uv (M.rot d_uv) (M.rot z) = d_vu
      rw [Equiv.swap_apply_of_ne_of_ne h2 h3, hm]
    change Equiv.swap d_vu (ρ₁ d_vu) (ρ₁ z) = ι q₁
    rw [hρ₁z, Equiv.swap_apply_left, hρ₁_vu]
  exact ⟨hq12, hq23, hq34, hq41, hother⟩

/-- In the edge-deleted rotation map `deleteEdgeMap M d.adj`, `facePerm` sends the first merged
quadrilateral dart `quadDartOne hG hM d` to `quadDartTwo hG hM d`. -/
theorem deleteEdgeMap_facePerm_quadOne [Finite V] {G : SimpleGraph V} (hV : 4 ≤ Nat.card V)
    (hG : G.IsMaximalPlanarGraph) {M : RotationMap G} (hM : M.IsSpherical) (d : G.Dart) :
    (deleteEdgeMap M d.adj).facePerm (quadDartOne hG hM d) = quadDartTwo hG hM d :=
  (deleteEdgeMap_facePerm_cases hV hG hM d).1

/-- In the edge-deleted rotation map `deleteEdgeMap M d.adj`, `facePerm` sends `quadDartTwo hG hM d`
to `quadDartThree hG hM d`. -/
theorem deleteEdgeMap_facePerm_quadTwo [Finite V] {G : SimpleGraph V} (hV : 4 ≤ Nat.card V)
    (hG : G.IsMaximalPlanarGraph) {M : RotationMap G} (hM : M.IsSpherical) (d : G.Dart) :
    (deleteEdgeMap M d.adj).facePerm (quadDartTwo hG hM d) = quadDartThree hG hM d :=
  (deleteEdgeMap_facePerm_cases hV hG hM d).2.1

/-- In the edge-deleted rotation map `deleteEdgeMap M d.adj`, `facePerm` sends
`quadDartThree hG hM d` to `quadDartFour hG hM d`. -/
theorem deleteEdgeMap_facePerm_quadThree [Finite V] {G : SimpleGraph V} (hV : 4 ≤ Nat.card V)
    (hG : G.IsMaximalPlanarGraph) {M : RotationMap G} (hM : M.IsSpherical) (d : G.Dart) :
    (deleteEdgeMap M d.adj).facePerm (quadDartThree hG hM d) = quadDartFour hG hM d :=
  (deleteEdgeMap_facePerm_cases hV hG hM d).2.2.1

/-- In the edge-deleted rotation map `deleteEdgeMap M d.adj`, `facePerm` sends
`quadDartFour hG hM d` back to `quadDartOne hG hM d`. -/
theorem deleteEdgeMap_facePerm_quadFour [Finite V] {G : SimpleGraph V} (hV : 4 ≤ Nat.card V)
    (hG : G.IsMaximalPlanarGraph) {M : RotationMap G} (hM : M.IsSpherical) (d : G.Dart) :
    (deleteEdgeMap M d.adj).facePerm (quadDartFour hG hM d) = quadDartOne hG hM d :=
  (deleteEdgeMap_facePerm_cases hV hG hM d).2.2.2.1

/-- Away from the two corner darts `quadDartTwo` and `quadDartFour`, `facePerm` on
`deleteEdgeMap M d.adj` agrees with `M.facePerm` under `deleteEdgeDartIncl`. -/
theorem deleteEdgeMap_facePerm_of_not_mem [Finite V] {G : SimpleGraph V} (hV : 4 ≤ Nat.card V)
    (hG : G.IsMaximalPlanarGraph) {M : RotationMap G} (hM : M.IsSpherical) (d : G.Dart)
    {w : (G.deleteEdges {s(d.fst, d.snd)}).Dart}
    (hw2 : w ≠ quadDartTwo hG hM d) (hw4 : w ≠ quadDartFour hG hM d) :
    deleteEdgeDartIncl d.fst d.snd ((deleteEdgeMap M d.adj).facePerm w) =
      M.facePerm (deleteEdgeDartIncl d.fst d.snd w) :=
  (deleteEdgeMap_facePerm_cases hV hG hM d).2.2.2.2 w hw2 hw4

private lemma minimalPeriod_eq_of_lt {α : Type*} [Finite α] (σ : Equiv.Perm α) (a : α) (m : ℕ)
    (hm_pos : 0 < m) (hm : (σ^[m]) a = a) (hlt : ∀ k : ℕ, 0 < k → k < m → (σ^[k]) a ≠ a) :
    Function.minimalPeriod (σ : α → α) a = m := by
  have hper : a ∈ Function.periodicPts (σ : α → α) := σ.injective.mem_periodicPts a
  have hpos : 0 < Function.minimalPeriod (σ : α → α) a :=
    Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hle : Function.minimalPeriod (σ : α → α) a ≤ m :=
    Function.IsPeriodicPt.minimalPeriod_le hm_pos hm
  by_contra hne
  exact hlt _ hpos (by omega) (Function.isPeriodicPt_minimalPeriod (σ : α → α) a)

/-- The four quadrilateral darts around the deleted edge `d.edge` each have face cycle length
`4` in `deleteEdgeMap M d.adj`. -/
theorem minimalPeriod_deleteEdgeMap_facePerm_quad [Finite V] {G : SimpleGraph V}
    (hV : 4 ≤ Nat.card V) (hG : G.IsMaximalPlanarGraph) {M : RotationMap G}
    (hM : M.IsSpherical) (d : G.Dart) :
    let M_C := deleteEdgeMap M d.adj
    let q₁ := quadDartOne hG hM d
    let q₂ := quadDartTwo hG hM d
    let q₃ := quadDartThree hG hM d
    let q₄ := quadDartFour hG hM d
    Function.minimalPeriod M_C.facePerm q₁ = 4 ∧
      Function.minimalPeriod M_C.facePerm q₂ = 4 ∧
      Function.minimalPeriod M_C.facePerm q₃ = 4 ∧
      Function.minimalPeriod M_C.facePerm q₄ = 4 := by
  intro M_C q₁ q₂ q₃ q₄
  let _ : Finite (G.deleteEdges {s(d.fst, d.snd)}).Dart :=
    Finite.of_injective Dart.toProd Dart.toProd_injective
  obtain ⟨huv, hux, huy, hvx, hvy, hxy⟩ := four_vertices_distinct hV hG hM d
  have h12 := deleteEdgeMap_facePerm_quadOne hV hG hM d
  have h23 := deleteEdgeMap_facePerm_quadTwo hV hG hM d
  have h34 := deleteEdgeMap_facePerm_quadThree hV hG hM d
  have h41 := deleteEdgeMap_facePerm_quadFour hV hG hM d
  have hstep : ∀ q ∈ ({q₁, q₂, q₃, q₄} : Set _),
      Function.minimalPeriod M_C.facePerm q = 4 := by
    intro q hq
    have h4 : (M_C.facePerm^[4]) q = q := by
      rcases hq with rfl | rfl | rfl | rfl
      · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
        rw [h12, h23, h34, h41]
      · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
        rw [h23, h34, h41, h12]
      · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
        rw [h34, h41, h12, h23]
      · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
        rw [h41, h12, h23, h34]
    refine minimalPeriod_eq_of_lt M_C.facePerm q 4 (by decide) h4 fun k hk0 hk4 ↦ ?_
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hq with rfl | rfl | rfl | rfl <;> rcases hk_cases with rfl | rfl | rfl <;>
      intro heq <;> have hfst := congrArg (·.fst) heq
    · rw [Function.iterate_one, h12] at hfst
      simp only [q₁, quadDartOne_fst, quadDartTwo_fst] at hfst
      exact hvx.symm hfst
    · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hfst
      rw [h12, h23] at hfst
      simp only [q₁, quadDartOne_fst, quadDartThree_fst] at hfst
      exact huv hfst
    · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hfst
      rw [h12, h23, h34] at hfst
      simp only [q₁, quadDartOne_fst, quadDartFour_fst] at hfst
      exact hvy.symm hfst
    · rw [Function.iterate_one, h23] at hfst
      simp only [q₂, quadDartTwo_fst, quadDartThree_fst] at hfst
      exact hux hfst
    · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hfst
      rw [h23, h34] at hfst
      simp only [q₂, quadDartTwo_fst, quadDartFour_fst] at hfst
      exact hxy.symm hfst
    · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hfst
      rw [h23, h34, h41] at hfst
      simp only [q₂, quadDartTwo_fst, quadDartOne_fst] at hfst
      exact hvx hfst
    · rw [Function.iterate_one, h34] at hfst
      simp only [q₃, quadDartThree_fst, quadDartFour_fst] at hfst
      exact huy.symm hfst
    · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hfst
      rw [h34, h41] at hfst
      simp only [q₃, quadDartThree_fst, quadDartOne_fst] at hfst
      exact huv.symm hfst
    · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hfst
      rw [h34, h41, h12] at hfst
      simp only [q₃, quadDartThree_fst, quadDartTwo_fst] at hfst
      exact hux.symm hfst
    · rw [Function.iterate_one, h41] at hfst
      simp only [q₄, quadDartFour_fst, quadDartOne_fst] at hfst
      exact hvy hfst
    · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hfst
      rw [h41, h12] at hfst
      simp only [q₄, quadDartFour_fst, quadDartTwo_fst] at hfst
      exact hxy hfst
    · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hfst
      rw [h41, h12, h23] at hfst
      simp only [q₄, quadDartFour_fst, quadDartThree_fst] at hfst
      exact huy hfst
  exact ⟨hstep q₁ (Or.inl rfl), hstep q₂ (Or.inr (Or.inl rfl)),
    hstep q₃ (Or.inr (Or.inr (Or.inl rfl))), hstep q₄ (Or.inr (Or.inr (Or.inr rfl)))⟩

/-- Every dart outside the four-cycle `{quadDartOne, quadDartTwo, quadDartThree, quadDartFour}`
retains face cycle length `3` in `deleteEdgeMap M d.adj`. -/
theorem minimalPeriod_deleteEdgeMap_facePerm_not_mem [Finite V] {G : SimpleGraph V}
    (hV : 4 ≤ Nat.card V) (hG : G.IsMaximalPlanarGraph) {M : RotationMap G}
    (hM : M.IsSpherical) (d : G.Dart) {w : (G.deleteEdges {s(d.fst, d.snd)}).Dart}
    (hw1 : w ≠ quadDartOne hG hM d) (hw2 : w ≠ quadDartTwo hG hM d)
    (hw3 : w ≠ quadDartThree hG hM d) (hw4 : w ≠ quadDartFour hG hM d) :
    Function.minimalPeriod (deleteEdgeMap M d.adj).facePerm w = 3 := by
  let M_C := deleteEdgeMap M d.adj
  let ι := deleteEdgeDartIncl (G := G) d.fst d.snd
  let q₁ := quadDartOne hG hM d
  let q₂ := quadDartTwo hG hM d
  let q₃ := quadDartThree hG hM d
  let q₄ := quadDartFour hG hM d
  have h12 := deleteEdgeMap_facePerm_quadOne hV hG hM d
  have h23 := deleteEdgeMap_facePerm_quadTwo hV hG hM d
  have h34 := deleteEdgeMap_facePerm_quadThree hV hG hM d
  have h41 := deleteEdgeMap_facePerm_quadFour hV hG hM d
  have hpres : ∀ u : (G.deleteEdges {s(d.fst, d.snd)}).Dart,
      (u ≠ q₁ ∧ u ≠ q₂ ∧ u ≠ q₃ ∧ u ≠ q₄) →
      (M_C.facePerm u ≠ q₁ ∧ M_C.facePerm u ≠ q₂ ∧
        M_C.facePerm u ≠ q₃ ∧ M_C.facePerm u ≠ q₄) := by
    rintro u ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; exact h4 (M_C.facePerm.injective (h.trans h41.symm))
    · intro h; exact h1 (M_C.facePerm.injective (h.trans h12.symm))
    · intro h; exact h2 (M_C.facePerm.injective (h.trans h23.symm))
    · intro h; exact h3 (M_C.facePerm.injective (h.trans h34.symm))
  have hiter : ∀ k : ℕ,
      ((M_C.facePerm^[k]) w ≠ q₁ ∧ (M_C.facePerm^[k]) w ≠ q₂ ∧
        (M_C.facePerm^[k]) w ≠ q₃ ∧ (M_C.facePerm^[k]) w ≠ q₄) ∧
      ι ((M_C.facePerm^[k]) w) = (M.facePerm^[k]) (ι w) := by
    intro k
    induction k with
    | zero => exact ⟨⟨hw1, hw2, hw3, hw4⟩, rfl⟩
    | succ k ih =>
      obtain ⟨hneq, hi⟩ := ih
      simp only [Function.iterate_succ_apply']
      refine ⟨hpres _ hneq, ?_⟩
      exact (deleteEdgeMap_facePerm_of_not_mem hV hG hM d hneq.2.1 hneq.2.2.2).trans
        (congrArg M.facePerm hi)
  let _ : Finite (G.deleteEdges {s(d.fst, d.snd)}).Dart :=
    Finite.of_injective Dart.toProd Dart.toProd_injective
  have h3 : (M_C.facePerm^[3]) w = w := by
    apply deleteEdgeDartIncl_injective d.fst d.snd
    change ι ((M_C.facePerm^[3]) w) = ι w
    rw [(hiter 3).2]
    exact facePerm_cube hG hM (ι w)
  have hlt : ∀ k : ℕ, 0 < k → k < 3 → (M_C.facePerm^[k]) w ≠ w := by
    intro k hk0 hk3 heq
    have hmeq : (M.facePerm^[k]) (ι w) = ι w := by
      rw [← (hiter k).2, heq]
    have hmper : Function.IsPeriodicPt (M.facePerm : G.Dart → G.Dart) k (ι w) := hmeq
    have hper3 : Function.minimalPeriod M.facePerm (ι w) = 3 :=
      minimalPeriod_facePerm_eq_three hG hM (ι w)
    exact Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod hk0.ne' (hper3 ▸ hk3) hmper
  exact minimalPeriod_eq_of_lt M_C.facePerm w 3 (by decide) h3 hlt

end EdgeDeletedFaces

section FlipMaximalPlanarity

variable {V : Type u}

/-- The spherical rotation map on `flipGraph M d` obtained by deleting `d.edge` from `M` and
inserting `s(faceOpp M d, faceOpp M d.symm)` across the resulting quadrilateral face. -/
noncomputable def flipRotationMap [Finite V] {G : SimpleGraph V} (hG : G.IsMaximalPlanarGraph)
    {M : RotationMap G} (hM : M.IsSpherical) {d : G.Dart} (hf : IsFlippableDart M d) :
    RotationMap (flipGraph M d) :=
  let M_C := deleteEdgeMap M d.adj
  let q₂ := quadDartTwo hG hM d
  let q₄ := quadDartFour hG hM d
  addFaceEdgeMap M_C hf.1 (fun h ↦ hf.2 h.1) q₂ q₄
    (quadDartTwo_fst hG hM d) (quadDartFour_fst hG hM d)

/-- `flipRotationMap hG hM hf` is spherical. -/
theorem isSpherical_flipRotationMap [Finite V] {G : SimpleGraph V} (hG : G.IsMaximalPlanarGraph)
    {M : RotationMap G} (hM : M.IsSpherical) {d : G.Dart} (hf : IsFlippableDart M d) :
    (flipRotationMap hG hM hf).IsSpherical := by
  have hV : 4 ≤ Nat.card V := hf.four_le_natCard hG
  have hconn : (G.deleteEdges {d.edge}).Connected :=
    connected_deleteEdges_of_isMaximalPlanarGraph hG hM d
  have hM_C : (deleteEdgeMap M d.adj).IsSpherical := hM.deleteEdge d.adj
  have hface : (deleteEdgeMap M d.adj).facePerm.SameCycle
      (quadDartTwo hG hM d) (quadDartFour hG hM d) := by
    refine ⟨2, ?_⟩
    rw [zpow_two, Equiv.Perm.mul_apply, deleteEdgeMap_facePerm_quadTwo hV hG hM d,
      deleteEdgeMap_facePerm_quadThree hV hG hM d]
  exact hM_C.addFaceEdge hconn hf.1 (fun h ↦ hf.2 h.1)
    (quadDartTwo hG hM d) (quadDartFour hG hM d)
    (quadDartTwo_fst hG hM d) (quadDartFour_fst hG hM d) hface

/-- The diagonal flip `flipGraph M d` of a flippable dart in a maximal planar graph is maximal
planar. -/
theorem isMaximalPlanarGraph_flipGraph [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) {M : RotationMap G} (hM : M.IsSpherical)
    {d : G.Dart} (hf : IsFlippableDart M d) :
    (flipGraph M d).IsMaximalPlanarGraph := by
  refine isMaximalPlanarGraph_of_isSpherical_rotationMap hG.1
    (isSpherical_flipRotationMap hG hM hf) ?_
  rw [edgeSet_ncard_flipGraph hf]
  exact hG.2.2

end FlipMaximalPlanarity

end Papers.arxiv_2609_02389
