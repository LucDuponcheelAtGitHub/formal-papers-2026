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

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.SphereTriangulation
public import PaperLib.Combinatorics.GraphMinor.PlanarAccessWhitney
public import PaperLib.Combinatorics.StructuralDecomposition.KuratowskiSeparators
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarMap
public import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarMap
public import Papers.arxiv_2609_02389.Basic

import PaperLib.Combinatorics.FrameworkGlobalRigidity.PlanarSparsity
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Maximal Planar Triangulations, Planarity Bridges, Connectivity, and Degree Bounds

Planarity bridges, combinatorial $2$- and $3$-vertex connectivity, Euler edge-count and degree
bounds, and existence of spherical rotation maps for finite maximal planar graphs
(`arXiv:2609.02389v1`, under standard Lean axioms).

## Main declarations

* `Papers.arxiv_2609_02389.isWagnerPlanar_of_isMaximalPlanarGraph`,
  `Papers.arxiv_2609_02389.isMapPlanar_of_isSpherical_rotationMap`,
  `Papers.arxiv_2609_02389.isWagnerPlanar_of_isSpherical_rotationMap`,
  `Papers.arxiv_2609_02389.isKuratowskiPlanar_of_isSpherical_rotationMap`,
  `Papers.arxiv_2609_02389.isMaximalPlanarGraph_of_isSpherical_rotationMap`:
  bridges between `SimpleGraph.IsMaximalPlanarGraph`, `SimpleGraph.IsWagnerPlanar`,
  `SimpleGraph.IsKuratowskiPlanar`, and spherical `SimpleGraph.RotationMap`s.
* `Papers.arxiv_2609_02389.toPlanarMap_of_isSpherical`, `Papers.arxiv_2609_02389.ofPlanarMap`,
  `Papers.arxiv_2609_02389.isSpherical_ofPlanarMap`,
  `Papers.arxiv_2609_02389.isMaximalPlanarGraph_of_planarMap`:
  equivalences between spherical `RotationMap`s and `SimpleGraph.PlanarMap`s.
* `Papers.arxiv_2609_02389.isVertexConnected_two_of_isMaximalPlanarGraph`,
  `Papers.arxiv_2609_02389.isVertexConnected_three_of_isMaximalPlanarGraph`,
  `Papers.arxiv_2609_02389.isVertexConnected_two_of_isMaximalPlanarGraph_all`,
  `Papers.arxiv_2609_02389.connected_of_isMaximalPlanarGraph`,
  `Papers.arxiv_2609_02389.nonempty_dart_of_isMaximalPlanarGraph`:
  combinatorial $2$- and $3$-connectivity under standard Lean axioms.
* `Papers.arxiv_2609_02389.card_edgeFinset_of_isMaximalPlanarGraph`,
  `Papers.arxiv_2609_02389.two_mul_card_edgeFinset_of_isMaximalPlanarGraph`,
  `Papers.arxiv_2609_02389.sum_degrees_of_isMaximalPlanarGraph`,
  `Papers.arxiv_2609_02389.three_le_ncard_neighborSet_of_isMaximalPlanarGraph`,
  `Papers.arxiv_2609_02389.three_le_degree_of_isMaximalPlanarGraph`,
  `Papers.arxiv_2609_02389.exists_ncard_neighborSet_le_five_of_isMaximalPlanarGraph`,
  `Papers.arxiv_2609_02389.exists_degree_le_five_of_isMaximalPlanarGraph`:
  edge counts and the $3 \le \delta(G) \le 5$ minimum-degree bounds.
* `Papers.arxiv_2609_02389.exists_spherical_rotationMap_of_isMaximalPlanarGraph`:
  every finite maximal planar graph admits a spherical `RotationMap`.

## Source correspondence

Formalizes the background planarity, $3$-connectivity, and minimum-degree bounds used in
Section 4, Section 5, and Appendices A--E of
`maximal_planar_edge_reconstruction_v2.tex`
(`arXiv:2609.02389v1`).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2609_02389

open Equiv Equiv.Perm SimpleGraph TauCeti

universe u v

/-! ### 1. Planarity Bridges, Connectivity, Degree Bounds, and Small Orders -/

section PlanarityAndConnectivity

variable {V : Type u} {W : Type v}

/-- Every maximal planar graph is Wagner-planar. -/
theorem isWagnerPlanar_of_isMaximalPlanarGraph {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) : G.IsWagnerPlanar :=
  isWagnerPlanar_of_not_isTopologicalMinor hG.2.1.1 hG.2.1.2

/-- Every finite graph admitting a spherical `RotationMap` is map-planar. -/
theorem isMapPlanar_of_isSpherical_rotationMap [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) : G.IsMapPlanar := by
  let _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  have hmap : IsPlanarMap M.rot (paDartSymm G) := by
    refine ⟨Dart.symm_involutive, ?_⟩
    have hS : orbitCount M.rot + orbitCount (paDartSymm G) + orbitCount M.facePerm =
        Nat.card G.Dart +
          2 * Nat.card (MulAction.orbitRel.Quotient
            (Subgroup.closure ({M.rot, paDartSymm G} : Set (Perm G.Dart))) G.Dart) := hM
    have hfp : M.facePerm = M.rot * paDartSymm G := by
      rw [M.rot_eq_facePerm_mul_symm, mul_assoc, dartSymmPerm_mul_self, mul_one]
    rw [hfp, orbitCount_mul_comm M.rot (paDartSymm G)] at hS
    exact hS
  let e : G.Dart ≃ Fin (Fintype.card G.Dart) := Fintype.equivFin G.Dart
  refine ⟨Fintype.card G.Dart, e.permCongr M.rot, e.permCongr (paDartSymm G),
    fun i ↦ some (e.symm i).fst, hmap.permCongr e, fun x ↦ ?_, fun x y w hx hy ↦ ?_,
    fun a b hab ↦ ?_⟩
  · simp [M.fst_rot]
  · have hfx : (e.symm x).fst = w := Option.some.inj hx
    have hfy : (e.symm y).fst = w := Option.some.inj hy
    obtain ⟨k, hk⟩ := M.sameCycle_rot (hfx.trans hfy.symm)
    refine ⟨k, ?_⟩
    have hz : e.permCongr M.rot ^ k = e.permCongr (M.rot ^ k) :=
      (map_zpow e.permCongrHom M.rot k).symm
    rw [hz, Equiv.permCongr_apply, hk, Equiv.apply_symm_apply]
  · refine ⟨e ⟨(a, b), hab⟩, by simp, ?_⟩
    simp

/-- Every finite graph admitting a spherical `RotationMap` is Wagner-planar. -/
theorem isWagnerPlanar_of_isSpherical_rotationMap [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) : G.IsWagnerPlanar :=
  (isMapPlanar_of_isSpherical_rotationMap hM).isWagnerPlanar

/-- Every finite graph admitting a spherical `RotationMap` is Kuratowski-planar. -/
theorem isKuratowskiPlanar_of_isSpherical_rotationMap [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) : G.IsKuratowskiPlanar :=
  (isWagnerPlanar_of_isSpherical_rotationMap hM).isKuratowskiPlanar

/-- A finite graph on at least `3` vertices with a spherical `RotationMap` and `|E| + 6 = 3|V|`
is maximal planar. -/
theorem isMaximalPlanarGraph_of_isSpherical_rotationMap [Finite V] {G : SimpleGraph V}
    (hV : 3 ≤ Nat.card V) {M : RotationMap G} (hM : M.IsSpherical)
    (hedge : G.edgeSet.ncard + 6 = 3 * Nat.card V) : G.IsMaximalPlanarGraph :=
  ⟨hV, isKuratowskiPlanar_of_isSpherical_rotationMap hM, hedge⟩

/-- Converting a `RotationMap` on a finite connected graph with at least one dart into a
`ThomassenPlanarMap` (`SimpleGraph.PlanarMap`). -/
def toPlanarMap_of_isSpherical {G : SimpleGraph V} (hconn : G.Connected)
    [Nonempty G.Dart] (M : RotationMap G) (hM : M.IsSpherical) : PlanarMap G where
  rot := M.rot
  rot_fst := M.fst_rot
  sameCycle_of_fst_eq _ _ h := M.sameCycle_rot h
  euler_eq_two := by
    have hS := (M.isSpherical_iff_of_connected hconn).mp hM
    have hfp : M.facePerm = M.rot * paDartSymm G := by
      rw [M.rot_eq_facePerm_mul_symm, mul_assoc, dartSymmPerm_mul_self, mul_one]
    have hsym : G.dartSymmPerm = paDartSymm G := Equiv.ext fun _ ↦ rfl
    rw [hfp, orbitCount_mul_comm M.rot (paDartSymm G), ← hsym] at hS
    exact_mod_cast hS

/-- Converting a `SimpleGraph.PlanarMap` into a `RotationMap`. -/
def ofPlanarMap {G : SimpleGraph V} (M : PlanarMap G) : RotationMap G where
  rot := M.rot
  fst_rot := M.rot_fst
  sameCycle_rot h := M.sameCycle_of_fst_eq _ _ h

/-- A `SimpleGraph.PlanarMap` on a connected graph with at least one dart yields a spherical
`RotationMap`. -/
theorem isSpherical_ofPlanarMap {G : SimpleGraph V} (hconn : G.Connected)
    [Nonempty G.Dart] (M : PlanarMap G) : (ofPlanarMap M).IsSpherical := by
  rw [(ofPlanarMap M).isSpherical_iff_of_connected hconn]
  have hE := M.euler_eq_two
  have hsym : G.dartSymmPerm = paDartSymm G := Equiv.ext fun _ ↦ rfl
  have hfp : (ofPlanarMap M).facePerm = (ofPlanarMap M).rot * paDartSymm G := by
    rw [(ofPlanarMap M).rot_eq_facePerm_mul_symm, mul_assoc, dartSymmPerm_mul_self, mul_one]
  change (orbitCount M.rot : ℤ) + orbitCount G.dartSymmPerm +
    orbitCount (G.dartSymmPerm * M.rot) = (Nat.card G.Dart : ℤ) + 2 at hE
  rw [hsym, orbitCount_mul_comm (paDartSymm G) M.rot] at hE
  have hfp' : (ofPlanarMap M).facePerm = M.rot * paDartSymm G := hfp
  rw [← hfp'] at hE
  exact Nat.cast_injective (R := ℤ) hE

/-- Every finite connected graph on at least `3` vertices admitting a `PlanarMap` and satisfying
`|E| + 6 = 3|V|` is maximal planar. -/
theorem isMaximalPlanarGraph_of_planarMap [Finite V] {G : SimpleGraph V} (hV : 3 ≤ Nat.card V)
    (hconn : G.Connected) [Nonempty G.Dart] (M : PlanarMap G)
    (hedge : G.edgeSet.ncard + 6 = 3 * Nat.card V) : G.IsMaximalPlanarGraph :=
  isMaximalPlanarGraph_of_isSpherical_rotationMap hV (isSpherical_ofPlanarMap hconn M) hedge

private theorem edgeSet_ncard_sup_singleton {V : Type*} [Finite V] {G : SimpleGraph V}
    {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).edgeSet.ncard = G.edgeSet.ncard + 1 := by
  have heq : (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).edgeSet = insert s(u, v) G.edgeSet := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [mem_edgeSet, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Set.mem_insert_iff,
      Sym2.eq_iff]
    constructor
    · rintro (h | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩)
      · exact Or.inr h
      · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
    · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h)
      · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩
      · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, huv.symm⟩
      · exact Or.inl h
  have hnot : s(u, v) ∉ G.edgeSet := hnadj
  rw [heq, Set.ncard_insert_of_notMem hnot (Set.toFinite G.edgeSet)]

private theorem isEdgeMaximalKuratowski_of_isMaximalPlanarGraph [Finite V]
    {G : SimpleGraph V} (hG : G.IsMaximalPlanarGraph) :
    ∀ u v : V, u ≠ v → ¬ G.Adj u v →
      ¬ (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).IsKuratowskiPlanar := by
  let _ : Fintype V := Fintype.ofFinite V
  intro u v huv hnadj hK
  let G' := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  have hW' : G'.IsWagnerPlanar := isWagnerPlanar_of_not_isTopologicalMinor hK.1 hK.2
  have hV3 : 3 ≤ Fintype.card V := by
    rw [← Nat.card_eq_fintype_card]; exact hG.1
  have hbound := hW'.ncard_edgeSet_add_six_le hV3
  have hinc := edgeSet_ncard_sup_singleton huv hnadj
  have hedge := hG.2.2
  rw [Nat.card_eq_fintype_card] at hedge
  dsimp only [G'] at hbound
  omega

/-- Every maximal planar graph on at least `4` vertices is `2`-vertex-connected. -/
theorem isVertexConnected_two_of_isMaximalPlanarGraph [Finite V] {G : SimpleGraph V}
    (hV : 4 ≤ Nat.card V) (hG : G.IsMaximalPlanarGraph) : G.IsVertexConnected 2 :=
  isVertexConnected_two_of_maximal_isKuratowskiPlanar hG.2.1 hV
    (isEdgeMaximalKuratowski_of_isMaximalPlanarGraph hG)

/-- Every maximal planar graph on at least `4` vertices is `3`-vertex-connected, proved purely
combinatorially from Kuratowski-separator splitting and the Wagner Euler edge bound. -/
theorem isVertexConnected_three_of_isMaximalPlanarGraph [Finite V] {G : SimpleGraph V}
    (hV : 4 ≤ Nat.card V) (hG : G.IsMaximalPlanarGraph) : G.IsVertexConnected 3 := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  have h2 : G.IsVertexConnected 2 := isVertexConnected_two_of_isMaximalPlanarGraph hV hG
  have hmax := isEdgeMaximalKuratowski_of_isMaximalPlanarGraph hG
  have hwag := isWagnerPlanar_of_isMaximalPlanarGraph hG
  rw [isVertexConnected_iff]
  refine ⟨by rw [ENat.card_eq_coe_natCard]; exact_mod_cast hV, fun S hS ↦ ?_⟩
  by_contra hnotpre
  have hSfin : S.Finite := Set.toFinite S
  have hScard : S.ncard ≤ 2 := by
    have h1 : (S.ncard : ℕ∞) = S.encard := hSfin.cast_ncard_eq
    have hlt : S.ncard < 3 := by exact_mod_cast h1.trans_lt hS
    omega
  have hnot_le1 : ¬ S.ncard ≤ 1 := by
    intro hle1
    have hlt2 : S.encard < (2 : ℕ∞) := by
      rw [← hSfin.cast_ncard_eq]
      exact_mod_cast (show S.ncard < 2 by omega)
    exact hnotpre ((isVertexConnected_iff.mp h2).2 hlt2)
  have hScard2 : S.ncard = 2 := by omega
  obtain ⟨x, y, hxy, hSeq⟩ := Set.ncard_eq_two.mp hScard2
  subst hSeq
  have hne_ind : Nonempty ({x, y}ᶜ : Set V) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have hsub : (Set.univ : Set V) ⊆ {x, y} := fun w _ ↦ by
      by_contra hnw; exact hne.false ⟨w, hnw⟩
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_pair hxy, Set.ncard_univ] at hle
    omega
  obtain ⟨hadj, A, B, hAne, hBne, hdisjAB, hxA, hyA, hxB, hyB, hcover, hsep⟩ :=
    adj_of_two_separator_of_maximal_isKuratowskiPlanar hG.2.1 hV hmax hxy hnotpre
  let V₁ : Set V := A ∪ {x, y}
  let V₂ : Set V := B ∪ {x, y}
  have hunion : V₁ ∪ V₂ = Set.univ := by
    ext w
    simp only [V₁, V₂, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ,
      iff_true]
    rcases hcover w with hw | hw | rfl | rfl
    · exact Or.inl (Or.inl hw)
    · exact Or.inr (Or.inl hw)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr rfl))
  have hinter : V₁ ∩ V₂ = {x, y} := by
    ext w
    simp only [V₁, V₂, Set.mem_inter_iff, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hwA | hwxy, hwB | hwxy'⟩
      · exact (Set.disjoint_left.mp hdisjAB hwA hwB).elim
      · exact hwxy'
      · exact hwxy
      · exact hwxy
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
      · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩
  have hVsum : V₁.ncard + V₂.ncard = Nat.card V + 2 := by
    have h := Set.ncard_union_add_ncard_inter V₁ V₂ (Set.toFinite V₁) (Set.toFinite V₂)
    rw [hunion, hinter, Set.ncard_pair hxy, Set.ncard_univ] at h
    exact h.symm
  have hV₁_ge3 : 3 ≤ Fintype.card V₁ := by
    obtain ⟨a, ha⟩ := hAne
    have ha_ne_x : a ≠ x := fun h ↦ hxA (h ▸ ha)
    have ha_ne_y : a ≠ y := fun h ↦ hyA (h ▸ ha)
    have hsub : ({a, x, y} : Set V) ⊆ V₁ := by
      intro w hw
      rcases hw with rfl | rfl | rfl
      · exact Or.inl ha
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have h3 : ({a, x, y} : Set V).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [ha_ne_x, ha_ne_y]), Set.ncard_pair hxy]
    have hle := Set.ncard_le_ncard hsub (Set.toFinite V₁)
    rw [h3, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hle
    exact hle
  have hV₂_ge3 : 3 ≤ Fintype.card V₂ := by
    obtain ⟨b, hb⟩ := hBne
    have hb_ne_x : b ≠ x := fun h ↦ hxB (h ▸ hb)
    have hb_ne_y : b ≠ y := fun h ↦ hyB (h ▸ hb)
    have hsub : ({b, x, y} : Set V) ⊆ V₂ := by
      intro w hw
      rcases hw with rfl | rfl | rfl
      · exact Or.inl hb
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have h3 : ({b, x, y} : Set V).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hb_ne_x, hb_ne_y]), Set.ncard_pair hxy]
    have hle := Set.ncard_le_ncard hsub (Set.toFinite V₂)
    rw [h3, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hle
    exact hle
  have hW₁ : (G.induce V₁).IsWagnerPlanar := hwag.of_isMinor (isMinor_induce G V₁)
  have hW₂ : (G.induce V₂).IsWagnerPlanar := hwag.of_isMinor (isMinor_induce G V₂)
  have hb₁ := hW₁.ncard_edgeSet_add_six_le hV₁_ge3
  have hb₂ := hW₂.ncard_edgeSet_add_six_le hV₂_ge3
  let E₁ : Set (Sym2 V) := Sym2.map Subtype.val '' (G.induce V₁).edgeSet
  let E₂ : Set (Sym2 V) := Sym2.map Subtype.val '' (G.induce V₂).edgeSet
  have hE₁_card : E₁.ncard = (G.induce V₁).edgeSet.ncard :=
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hE₂_card : E₂.ncard = (G.induce V₂).edgeSet.ncard :=
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hE_union : G.edgeSet = E₁ ∪ E₂ := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    constructor
    · intro hab
      have hadj' : G.Adj a b := hab
      rcases hcover a with haA | haB | rfl | rfl
      · have hbV₁ : b ∈ V₁ := by
          rcases hcover b with hbA | hbB | rfl | rfl
          · exact Or.inl hbA
          · exact (hsep hadj' haA hbB).elim
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        exact Or.inl ⟨s(⟨a, Or.inl haA⟩, ⟨b, hbV₁⟩), hadj', rfl⟩
      · have hbV₂ : b ∈ V₂ := by
          rcases hcover b with hbA | hbB | rfl | rfl
          · exact (hsep hadj'.symm hbA haB).elim
          · exact Or.inl hbB
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        exact Or.inr ⟨s(⟨a, Or.inl haB⟩, ⟨b, hbV₂⟩), hadj', rfl⟩
      · rcases hcover b with hbA | hbB | hbx | rfl
        · exact Or.inl ⟨s(⟨a, Or.inr (Or.inl rfl)⟩, ⟨b, Or.inl hbA⟩), hadj', rfl⟩
        · exact Or.inr ⟨s(⟨a, Or.inr (Or.inl rfl)⟩, ⟨b, Or.inl hbB⟩), hadj', rfl⟩
        · exact (hadj'.ne hbx.symm).elim
        · exact Or.inl ⟨s(⟨a, Or.inr (Or.inl rfl)⟩, ⟨b, Or.inr (Or.inr rfl)⟩), hadj', rfl⟩
      · rcases hcover b with hbA | hbB | rfl | hby
        · exact Or.inl ⟨s(⟨a, Or.inr (Or.inr rfl)⟩, ⟨b, Or.inl hbA⟩), hadj', rfl⟩
        · exact Or.inr ⟨s(⟨a, Or.inr (Or.inr rfl)⟩, ⟨b, Or.inl hbB⟩), hadj', rfl⟩
        · exact Or.inl ⟨s(⟨a, Or.inr (Or.inr rfl)⟩, ⟨b, Or.inr (Or.inl rfl)⟩), hadj', rfl⟩
        · exact (hadj'.ne hby.symm).elim
    · rintro (⟨e', he', heq⟩ | ⟨e', he', heq⟩)
      · rw [← heq]
        induction e' using Sym2.ind with | _ a' b' => exact he'
      · rw [← heq]
        induction e' using Sym2.ind with | _ a' b' => exact he'
  have hxy_inter : s(x, y) ∈ E₁ ∩ E₂ := by
    refine ⟨⟨s(⟨x, Or.inr (Or.inl rfl)⟩, ⟨y, Or.inr (Or.inr rfl)⟩), hadj, rfl⟩,
      ⟨s(⟨x, Or.inr (Or.inl rfl)⟩, ⟨y, Or.inr (Or.inr rfl)⟩), hadj, rfl⟩⟩
  have hE_inter_pos : 1 ≤ (E₁ ∩ E₂).ncard :=
    (Set.ncard_singleton s(x, y)).symm.trans_le
      (Set.ncard_le_ncard (Set.singleton_subset_iff.mpr hxy_inter) (Set.toFinite _))
  have hE_sum := Set.ncard_union_add_ncard_inter E₁ E₂ (Set.toFinite E₁) (Set.toFinite E₂)
  rw [← hE_union, hE₁_card, hE₂_card] at hE_sum
  have hV₁_eq : V₁.ncard = Fintype.card V₁ := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hV₂_eq : V₂.ncard = Fintype.card V₂ := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hedge := hG.2.2
  omega

/-- Every maximal planar graph on at least `3` vertices is `2`-vertex-connected. -/
theorem isVertexConnected_two_of_isMaximalPlanarGraph_all [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) : G.IsVertexConnected 2 := by
  by_cases h4 : 4 ≤ Nat.card V
  · exact isVertexConnected_two_of_isMaximalPlanarGraph h4 hG
  · have h3 : Nat.card V = 3 := by have := hG.1; omega
    let _ : Fintype V := Fintype.ofFinite V
    classical
    have hcard : Fintype.card V = 3 := by rwa [← Nat.card_eq_fintype_card]
    have hedge : G.edgeFinset.card = 3 := by
      have := hG.2.2
      rw [← G.coe_edgeFinset, Set.ncard_coe_finset, h3] at this
      omega
    have htop : (⊤ : SimpleGraph V).edgeFinset.card = 3 := by
      rw [card_edgeFinset_top_eq_card_choose_two, hcard]; decide
    have hGtop : G = ⊤ := by
      ext u v
      constructor
      · intro hadj; exact hadj.ne
      · intro hne
        by_contra hnadj
        have hssub : G.edgeFinset ⊂ (⊤ : SimpleGraph V).edgeFinset := by
          rw [Finset.ssubset_iff_of_subset (fun e _ ↦ by
            induction e using Sym2.ind with | _ a b =>
            exact mem_edgeFinset.mpr (G.ne_of_adj (mem_edgeFinset.mp ‹_›)))]
          refine ⟨s(u, v), mem_edgeFinset.mpr hne, fun hm ↦ hnadj (mem_edgeFinset.mp hm)⟩
        have hlt := Finset.card_lt_card hssub
        omega
    rw [hGtop, isVertexConnected_iff]
    refine ⟨by rw [ENat.card_eq_coe_natCard, h3]; decide, fun S hS ↦ ?_⟩
    have hSfin : S.Finite := Set.toFinite S
    have hScard : S.ncard ≤ 1 := by
      have h1 : (S.ncard : ℕ∞) = S.encard := hSfin.cast_ncard_eq
      have hlt : S.ncard < 2 := by exact_mod_cast h1.trans_lt hS
      omega
    intro ⟨a, ha⟩ ⟨b, hb⟩
    by_cases hab : a = b
    · subst hab; exact Reachable.refl _
    · exact Adj.reachable (show ((⊤ : SimpleGraph V).induce Sᶜ).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)

/-- Every maximal planar graph on at least `3` vertices is connected. -/
theorem connected_of_isMaximalPlanarGraph [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) : G.Connected :=
  (isVertexConnected_two_of_isMaximalPlanarGraph_all hG).connected (by decide)

/-- Every maximal planar graph on a finite vertex type has at least one dart. -/
theorem nonempty_dart_of_isMaximalPlanarGraph [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) : Nonempty G.Dart := by
  classical
  have hpos : 0 < G.edgeSet.ncard := by have := hG.1; have := hG.2.2; omega
  obtain ⟨e, he⟩ := (Set.ncard_pos (Set.toFinite G.edgeSet)).mp hpos
  induction e using Sym2.ind with | _ a b =>
  exact ⟨⟨(a, b), he⟩⟩

/-- In any maximal planar graph, `|E(G)| + 6 = 3 |V(G)|` for `edgeFinset.card`. -/
theorem card_edgeFinset_of_isMaximalPlanarGraph [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsMaximalPlanarGraph) :
    G.edgeFinset.card + 6 = 3 * Fintype.card V := by
  have h := hG.2.2
  rwa [← G.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at h

/-- In any maximal planar graph, `2 * |E(G)| + 12 = 6 * |V(G)|`. -/
theorem two_mul_card_edgeFinset_of_isMaximalPlanarGraph [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsMaximalPlanarGraph) :
    2 * G.edgeFinset.card + 12 = 6 * Fintype.card V := by
  have h := card_edgeFinset_of_isMaximalPlanarGraph hG
  omega

/-- Degree-sum identity for maximal planar graphs: `∑ v, deg(v) + 12 = 6 |V|`. -/
theorem sum_degrees_of_isMaximalPlanarGraph [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsMaximalPlanarGraph) :
    (∑ v : V, G.degree v) + 12 = 6 * Fintype.card V := by
  rw [G.sum_degrees_eq_twice_card_edges]
  exact two_mul_card_edgeFinset_of_isMaximalPlanarGraph hG

/-- Every vertex of a maximal planar graph on at least `4` vertices has degree at least `3`
(decidability-free form). -/
theorem three_le_ncard_neighborSet_of_isMaximalPlanarGraph [Finite V] {G : SimpleGraph V}
    (hV : 4 ≤ Nat.card V) (hG : G.IsMaximalPlanarGraph) (v : V) :
    3 ≤ (G.neighborSet v).ncard := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  have h3 := isVertexConnected_three_of_isMaximalPlanarGraph hV hG
  have hdeg : 3 ≤ G.degree v := h3.three_le_degree_of_three v
  rwa [← G.card_neighborSet_eq_degree, Fintype.card_eq_nat_card, Nat.card_coe_set_eq] at hdeg

/-- Every vertex of a maximal planar graph on at least `4` vertices has degree at least `3`. -/
theorem three_le_degree_of_isMaximalPlanarGraph [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hV : 4 ≤ Fintype.card V) (hG : G.IsMaximalPlanarGraph) (v : V) :
    3 ≤ G.degree v := by
  have hV' : 4 ≤ Nat.card V := by rwa [Nat.card_eq_fintype_card]
  have h := three_le_ncard_neighborSet_of_isMaximalPlanarGraph hV' hG v
  rwa [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree] at h

/-- Every maximal planar graph contains a vertex of degree at most `5` (decidability-free form). -/
theorem exists_ncard_neighborSet_le_five_of_isMaximalPlanarGraph [Finite V]
    {G : SimpleGraph V} (hG : G.IsMaximalPlanarGraph) :
    ∃ v : V, (G.neighborSet v).ncard ≤ 5 := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  by_contra! hall
  have hle : ∀ v : V, 6 ≤ G.degree v := fun v ↦ by
    have hv := hall v
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree] at hv
    omega
  have hsum_ge : 6 * Fintype.card V ≤ ∑ v : V, G.degree v :=
    calc 6 * Fintype.card V = ∑ _ : V, 6 := by simp [mul_comm]
      _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ hle v
  have hsum := sum_degrees_of_isMaximalPlanarGraph hG
  omega

/-- Every maximal planar graph contains a vertex of degree at most `5`. -/
theorem exists_degree_le_five_of_isMaximalPlanarGraph [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsMaximalPlanarGraph) :
    ∃ v : V, G.degree v ≤ 5 := by
  obtain ⟨v, hv⟩ := exists_ncard_neighborSet_le_five_of_isMaximalPlanarGraph hG
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree] at hv
  exact ⟨v, hv⟩

private def k3RotFn (d : (completeGraph (Fin 3)).Dart) : (completeGraph (Fin 3)).Dart :=
  ⟨(d.fst, if d.snd = d.fst + 1 then d.fst + 2 else d.fst + 1), by
    rcases d with ⟨⟨a, _⟩, _⟩
    dsimp only
    split_ifs <;> fin_cases a <;> decide⟩

private lemma k3RotFn_involutive : Function.Involutive k3RotFn := by
  intro ⟨⟨a, b⟩, hab⟩
  apply Dart.ext
  apply Prod.ext
  · rfl
  · dsimp [k3RotFn]
    fin_cases a <;> fin_cases b <;> dsimp only <;>
      first | exact absurd rfl hab | decide +revert

private def completeGraphFinThreeMap : RotationMap (completeGraph (Fin 3)) where
  rot := k3RotFn_involutive.toPerm k3RotFn
  fst_rot _ := rfl
  sameCycle_rot {d₁ d₂} hfst := by
    rcases d₁ with ⟨⟨a₁, b₁⟩, h₁⟩
    rcases d₂ with ⟨⟨a₂, b₂⟩, h₂⟩
    change a₁ = a₂ at hfst
    subst hfst
    by_cases heq : b₁ = b₂
    · subst heq; exact SameCycle.refl _ _
    · refine ⟨1, ?_⟩
      rw [zpow_one]
      apply Dart.ext
      apply Prod.ext
      · rfl
      · dsimp [k3RotFn]
        fin_cases a₁ <;> fin_cases b₁ <;> fin_cases b₂ <;> dsimp only <;>
          first | exact absurd rfl h₁ | exact absurd rfl h₂ | exact absurd rfl heq | decide +revert

private noncomputable def completeGraphFinThreeSphericalMap :
    { M : RotationMap (completeGraph (Fin 3)) // M.IsSpherical } := by
  let M := completeGraphFinThreeMap
  refine ⟨M, ?_⟩
  have hconn : (completeGraph (Fin 3)).Connected := ⟨fun a b ↦ by
    by_cases h : a = b
    · subst h; exact Reachable.refl _
    · exact Adj.reachable h⟩
  have _ : Nonempty (completeGraph (Fin 3)).Dart := ⟨⟨(0, 1), by decide⟩⟩
  rw [M.isSpherical_iff_of_connected hconn]
  have h1 : orbitCount M.rot = 3 := by
    rw [M.orbitCount_rot_eq_card (fun v ↦ ⟨v + 1, by fin_cases v <;> decide⟩),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have h2 : orbitCount (paDartSymm (completeGraph (Fin 3))) = 3 := by
    rw [RotationMap.orbitCount_dartSymmPerm_eq_card_edgeSet, Nat.card_eq_fintype_card,
      (completeGraph (Fin 3)).card_edgeSet,
      show (completeGraph (Fin 3)).edgeFinset.card = 3 by decide]
  have hfc : ∀ d : (completeGraph (Fin 3)).Dart,
      M.facePerm d = ⟨(d.snd, if d.fst = d.snd + 1 then d.snd + 2 else d.snd + 1), by
        rcases d with ⟨⟨a, b⟩, _⟩
        dsimp only
        split_ifs <;> fin_cases b <;> decide⟩ := by
    intro ⟨⟨a, b⟩, hab⟩
    rw [M.facePerm_apply]
    rfl
  have h3 : orbitCount M.facePerm = 2 := by
    let _ : Finite (completeGraph (Fin 3)).Dart :=
      Finite.of_injective Dart.toProd Dart.toProd_injective
    have hstep : ∀ d : (completeGraph (Fin 3)).Dart,
        decide ((M.facePerm d).snd = (M.facePerm d).fst + 1) =
          decide (d.snd = d.fst + 1) := by
      intro ⟨⟨a, b⟩, hab⟩
      rw [hfc]
      dsimp only
      fin_cases a <;> fin_cases b <;> dsimp only <;>
        first | exact absurd rfl hab | decide +revert
    have hpow : ∀ (n : ℕ) (d : (completeGraph (Fin 3)).Dart),
        decide (((M.facePerm ^ n) d).snd = ((M.facePerm ^ n) d).fst + 1) =
          decide (d.snd = d.fst + 1) := by
      intro n d
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', Perm.mul_apply, hstep, ih]
    let f : Quotient (SameCycle.setoid M.facePerm) → Bool :=
      Quotient.lift (fun d : (completeGraph (Fin 3)).Dart ↦ decide (d.snd = d.fst + 1))
        fun d₁ d₂ h ↦ by
          obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
          rw [← hn, hpow]
    have hbij : Function.Bijective f := by
      constructor
      · intro q₁ q₂ h
        induction q₁ using Quotient.inductionOn with | _ d₁ =>
        induction q₂ using Quotient.inductionOn with | _ d₂ =>
        apply Quotient.sound
        rcases d₁ with ⟨⟨a₁, b₁⟩, h₁⟩
        rcases d₂ with ⟨⟨a₂, b₂⟩, h₂⟩
        have hb : decide (b₁ = a₁ + 1) = decide (b₂ = a₂ + 1) := h
        have h1_0 : ∀ (x y : Fin 3) (hxy : (completeGraph (Fin 3)).Adj x y),
            y = x + 1 →
              M.facePerm.SameCycle ⟨(0, 1), by decide⟩ ⟨(x, y), hxy⟩ := by
          intro x y hxy heq
          subst heq
          fin_cases x <;> dsimp only
          · exact SameCycle.refl _ _
          · refine ⟨1, ?_⟩
            rw [zpow_one, hfc ⟨(0, 1), by decide⟩]
            apply Dart.ext; apply Prod.ext <;> dsimp only <;> decide
          · refine ⟨2, ?_⟩
            rw [zpow_two, Perm.mul_apply, hfc ⟨(0, 1), by decide⟩]
            have h01 : (⟨(1, if (0 : Fin 3) = 1 + 1 then 1 + 2 else 1 + 1), by decide⟩ :
                (completeGraph (Fin 3)).Dart) = ⟨(1, 2), by decide⟩ :=
              Dart.ext _ _ (Prod.ext rfl (by decide))
            rw [h01, hfc ⟨(1, 2), by decide⟩]
            apply Dart.ext; apply Prod.ext <;> dsimp only <;> decide
        have h2_0 : ∀ (x y : Fin 3) (hxy : (completeGraph (Fin 3)).Adj x y),
            y ≠ x + 1 →
              M.facePerm.SameCycle ⟨(0, 2), by decide⟩ ⟨(x, y), hxy⟩ := by
          intro x y hxy hne
          fin_cases x <;> fin_cases y <;> dsimp only
          · exact absurd rfl hxy
          · exact absurd (by decide : (1 : Fin 3) = 0 + 1) hne
          · exact SameCycle.refl _ _
          · refine ⟨2, ?_⟩
            rw [zpow_two, Perm.mul_apply, hfc ⟨(0, 2), by decide⟩]
            have h02 : (⟨(2, if (0 : Fin 3) = 2 + 1 then 2 + 2 else 2 + 1), by decide⟩ :
                (completeGraph (Fin 3)).Dart) = ⟨(2, 1), by decide⟩ :=
              Dart.ext _ _ (Prod.ext rfl (by decide))
            rw [h02, hfc ⟨(2, 1), by decide⟩]
            apply Dart.ext; apply Prod.ext <;> dsimp only <;> decide
          · exact absurd rfl hxy
          · exact absurd (by decide : (2 : Fin 3) = 1 + 1) hne
          · exact absurd (by decide : (0 : Fin 3) = 2 + 1) hne
          · refine ⟨1, ?_⟩
            rw [zpow_one, hfc ⟨(0, 2), by decide⟩]
            apply Dart.ext; apply Prod.ext <;> dsimp only <;> decide
          · exact absurd rfl hxy
        by_cases h11 : b₁ = a₁ + 1
        · have h22 : b₂ = a₂ + 1 := by simpa [h11] using hb
          exact (h1_0 a₁ b₁ h₁ h11).symm.trans (h1_0 a₂ b₂ h₂ h22)
        · have h22 : b₂ ≠ a₂ + 1 := by simpa [h11] using hb
          exact (h2_0 a₁ b₁ h₁ h11).symm.trans (h2_0 a₂ b₂ h₂ h22)
      · intro b
        cases b
        · exact ⟨Quotient.mk _ ⟨(0, 2), by decide⟩, rfl⟩
        · exact ⟨Quotient.mk _ ⟨(0, 1), by decide⟩, rfl⟩
    rw [orbitCount_def, Nat.card_congr (Equiv.ofBijective f hbij),
      Nat.card_eq_fintype_card, Fintype.card_bool]
  have h4 : Nat.card (completeGraph (Fin 3)).Dart = 6 := by
    rw [← RotationMap.two_mul_card_edgeSet_eq_card_dart, Nat.card_eq_fintype_card,
      (completeGraph (Fin 3)).card_edgeSet,
      show (completeGraph (Fin 3)).edgeFinset.card = 3 by decide]
  omega

/-- Every finite maximal planar graph admits a spherical `RotationMap`. -/
theorem exists_spherical_rotationMap_of_isMaximalPlanarGraph [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) : ∃ M : RotationMap G, M.IsSpherical := by
  by_cases h4 : 4 ≤ Nat.card V
  · exact exists_spherical_rotationMap_of_threeConnected_isWagnerPlanar
      (isVertexConnected_three_of_isMaximalPlanarGraph h4 hG)
      (isWagnerPlanar_of_isMaximalPlanarGraph hG)
  · have h3 : Nat.card V = 3 := by have := hG.1; omega
    obtain ⟨e⟩ := iso_completeGraph_fin_three_of_card_three h3 hG
    let M₃ := completeGraphFinThreeSphericalMap.1
    let hM₃ := completeGraphFinThreeSphericalMap.2
    refine ⟨M₃.mapIso e.symm, hM₃.mapIso e.symm⟩

end PlanarityAndConnectivity

end Papers.arxiv_2609_02389
