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

public import Papers.arxiv_2604_25829.Defs
public import Papers.arxiv_2604_25829.Theta4Blocks
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation

import Papers.arxiv_2604_25829.Theta4CommonNeighbors

/-!
# Adjacent Triangular Faces in $\Theta_4^{\mathrm{ind}}$-Free Planar Graphs

Proves `twoFaces_shared_edge_classification`, the structural dichotomy for two `3`-faces sharing an
edge in a `2`-vertex-connected $\Theta_4^{\mathrm{ind}}$-free planar rotation system on `5 ≤ |V|`
vertices (`main.tex:357-403`): the two `3`-faces span four distinct vertices `a, b, c, d` forming a
`4`-clique in `G`, and the triangular block containing them either has `5` edges (`\Theta_4`, with
the `4` outer darts not belonging to `3`-faces) or `6` edges (`K_4`, with at least `3` darts not
belonging to `3`-faces).

## Main declarations

* `twoFaces_shared_edge_classification`
-/

public section

open Equiv Equiv.Perm SimpleGraph TauCeti

namespace Papers.arxiv_2604_25829

section TwoFaceBlock

variable {V : Type*} {G : SimpleGraph V}

/-- Structural classification of two `3`-faces sharing an edge `d₀.edge` in a `2`-vertex-connected
$\Theta_4^{\mathrm{ind}}$-free planar graph on `5 ≤ |V|` vertices (`main.tex:357-403`): the block
has either `5` edges (`\Theta_4`) with four non-`3`-face boundary darts, or `6` edges (`K_4`) with
three non-`3`-face darts. -/
theorem twoFaces_shared_edge_classification [Finite V]
    (hV : 5 ≤ Nat.card V) (h2 : G.IsVertexConnected 2)
    (hpl : G.IsTopologicallyPlanar) (hfree : G.IsInducedSubgraphFree thetaFourGraph)
    (P : PlanarRotation G) (d₀ : G.Dart)
    (hT1 : (P.facePerm ^ 3) d₀ = d₀)
    (hT2 : (P.facePerm ^ 3) (P.facePerm d₀).symm = (P.facePerm d₀).symm) :
    let B := TriangularBlock.ofDart P d₀
    let a := d₀.fst
    let b := d₀.snd
    let c := (P.facePerm d₀).fst
    let d := (P.facePerm (P.facePerm d₀).symm).fst
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧ G.Adj a c ∧ G.Adj b d ∧
      ((∀ e : G.edgeSet, TriangularBlock.ofEdge P e = B ↔
          e.1 = s(a, b) ∨ e.1 = s(b, c) ∨ e.1 = s(c, d) ∨ e.1 = s(d, a) ∨ e.1 = s(a, c)) ∧
        (∀ x : G.Dart, (x.fst = b ∧ x.snd = a) ∨ (x.fst = c ∧ x.snd = b) ∨
            (x.fst = a ∧ x.snd = d) ∨ (x.fst = d ∧ x.snd = c) →
          (P.facePerm ^ 3) x ≠ x) ∨
       (∀ e : G.edgeSet, TriangularBlock.ofEdge P e = B ↔
          e.1 = s(a, b) ∨ e.1 = s(b, c) ∨ e.1 = s(c, d) ∨ e.1 = s(d, a) ∨
            e.1 = s(a, c) ∨ e.1 = s(b, d)) ∧
        ∃ ext : Finset G.Dart, ext.card = 3 ∧
          (∀ x ∈ ext, TriangularBlock.ofDart P x = B ∧ (P.facePerm ^ 3) x ≠ x)) := by
  classical
  set B := TriangularBlock.ofDart P d₀
  set a := d₀.fst
  set b := d₀.snd
  set d01 := P.facePerm d₀
  set c := d01.fst
  set d1 := d01.symm
  set d11 := P.facePerm d1
  set d := d11.fst
  have hst1 := threeFace_step P hT1
  have hst2 := threeFace_step P hT2
  have hab : G.Adj a b := d₀.adj
  have hca : G.Adj c a := by
    have h := d01.adj; rw [show d01.snd = a from hst1.1] at h; exact h
  have hbc : G.Adj b c := by
    have h := ((P.facePerm ^ 2) d₀).adj
    rw [show ((P.facePerm ^ 2) d₀).fst = b from hst1.2.2.1,
        show ((P.facePerm ^ 2) d₀).snd = c from hst1.2.1] at h
    exact h
  have hac : G.Adj a c := hca.symm
  have hd1_fst : d1.fst = a := hst1.1
  have hd1_snd : d1.snd = c := rfl
  have hda : G.Adj d a := by
    have h := d11.adj; rw [show d11.snd = a from hst2.1.trans hd1_fst] at h; exact h
  have hcd : G.Adj c d := by
    have h := ((P.facePerm ^ 2) d1).adj
    rw [show ((P.facePerm ^ 2) d1).fst = c from hst2.2.2.1.trans hd1_snd,
        show ((P.facePerm ^ 2) d1).snd = d from hst2.2.1] at h
    exact h
  have hne_ab : a ≠ b := hab.ne
  have hne_ac : a ≠ c := hac.ne
  have hne_ad : a ≠ d := hda.ne.symm
  have hne_bc : b ≠ c := hbc.ne
  have hne_cd : c ≠ d := hcd.ne
  have hne_bd : b ≠ d := by
    intro hbd
    have ha_sub : ∀ w : V, G.Adj a w → w = b ∨ w = c := by
      intro w hw
      have hrot_d0 : P.rot d₀ = d1 := hst1.2.2.2.2.1
      have hrot_d1 : P.rot d1 = d11.symm := hst2.2.2.2.2.1
      have h11_symm : d11.symm = d₀ := by
        apply dart_eq_of_fst_snd
        · exact hst2.1.trans hd1_fst
        · exact hbd.symm
      rw [h11_symm] at hrot_d1
      have h := adj_subset_pair_of_rot_twoCycle P hd1_fst.symm hrot_d0 hrot_d1 hw
      rw [hd1_snd] at h
      exact h
    have hc_sub : ∀ w : V, G.Adj c w → w = a ∨ w = b := by
      intro w hw
      have hrot_01 : P.rot d01 = ((P.facePerm ^ 2) d₀).symm := hst1.2.2.2.2.2.1
      have hrot_21 : P.rot ((P.facePerm ^ 2) d1) = d1.symm := hst2.2.2.2.2.2.2
      have hfst_eq : d01.fst = ((P.facePerm ^ 2) d1).fst := by
        change c = ((P.facePerm ^ 2) d1).fst
        rw [hst2.2.2.1, hd1_snd]
      have h_eq1 : ((P.facePerm ^ 2) d₀).symm = (P.facePerm ^ 2) d1 := by
        apply dart_eq_of_fst_snd
        · change ((P.facePerm ^ 2) d₀).snd = ((P.facePerm ^ 2) d1).fst
          rw [hst1.2.1, hst2.2.2.1, hd1_snd]
        · change ((P.facePerm ^ 2) d₀).fst = ((P.facePerm ^ 2) d1).snd
          rw [hst1.2.2.1, hst2.2.1]
          exact hbd
      have h_eq2 : d1.symm = d01 := Dart.symm_symm d01
      rw [h_eq1] at hrot_01
      rw [h_eq2] at hrot_21
      have h := adj_subset_pair_of_rot_twoCycle P hfst_eq hrot_01 hrot_21 hw
      rw [show d01.snd = a from hst1.1, show ((P.facePerm ^ 2) d1).snd = d from hst2.2.1] at h
      rw [← hbd] at h
      exact h
    exact not_isVertexConnected_two_of_pair_cut (by omega) ha_sub hc_sub h2
  have hbd : G.Adj b d := by
    have hcl := commonNeighbors_isClique_of_isInducedSubgraphFree_thetaFour hfree hac
    exact hcl ((mem_commonNeighbors G).mpr ⟨hab, hbc.symm⟩)
      ((mem_commonNeighbors G).mpr ⟨hda.symm, hcd⟩) hne_bd
  have hScard : ({a, b, c, d} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hne_ab, hne_ac, hne_ad]),
      Finset.card_insert_of_notMem (by simp [hne_bc, hne_bd]),
      Finset.card_pair hne_cd]
  have hScl : G.IsClique (({a, b, c, d} : Finset V) : Set V) := by
    intro u hu v hv huv
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
    all_goals first
      | exact (huv rfl).elim | exact hab | exact hac | exact hda.symm
      | exact hab.symm | exact hbc | exact hbd | exact hac.symm | exact hbc.symm
      | exact hcd | exact hda | exact hbd.symm | exact hcd.symm
  have he0_in_S :
      ∀ v ∈ (⟨d₀.edge, d₀.edge_mem⟩ : G.edgeSet).1, v ∈ ({a, b, c, d} : Finset V) := by
    intro v hv
    simp only [Dart.edge, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact Finset.mem_insert_self a _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self b _)
  have hall_in_S : ∀ e : G.edgeSet, TriangularBlock.ofEdge P e = B →
      e.1 = s(a, b) ∨ e.1 = s(b, c) ∨ e.1 = s(c, d) ∨ e.1 = s(d, a) ∨
        e.1 = s(a, c) ∨ e.1 = s(b, d) := by
    intro e he
    have he' : TriangularBlock.ofEdge P ⟨d₀.edge, d₀.edge_mem⟩ = TriangularBlock.ofEdge P e := by
      rw [← TriangularBlock.ofDart_apply]; exact he.symm
    have heqv := (triangularBlock_ofEdge_eq_iff P _ _).mp he'
    have hev := fourClique_block_edges_subset P hpl hfree hScard hScl he0_in_S e heqv
    rcases Sym2.exists.mp ⟨e.1, rfl⟩ with ⟨u, v, he_eq⟩
    have hu : u ∈ ({a, b, c, d} : Finset V) := hev u (he_eq ▸ Sym2.mem_mk_left u v)
    have hv : v ∈ ({a, b, c, d} : Finset V) := hev v (he_eq ▸ Sym2.mem_mk_right u v)
    have huv : u ≠ v := (G.mem_edgeSet.mp (he_eq ▸ e.2)).ne
    rw [he_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
    · exact (huv rfl).elim
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
    · exact Or.inl Sym2.eq_swap
    · exact (huv rfl).elim
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
    · exact Or.inr (Or.inl Sym2.eq_swap)
    · exact (huv rfl).elim
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))
    · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
    · exact (huv rfl).elim
  have hfive_in_B : ∀ e : G.edgeSet,
      (e.1 = s(a, b) ∨ e.1 = s(b, c) ∨ e.1 = s(c, d) ∨ e.1 = s(d, a) ∨ e.1 = s(a, c)) →
      TriangularBlock.ofEdge P e = B := by
    intro e he
    change TriangularBlock.ofEdge P e = TriangularBlock.ofDart P d₀
    rw [TriangularBlock.ofDart_apply, triangularBlock_ofEdge_eq_iff]
    have hd1_edge : (⟨d1.edge, d1.edge_mem⟩ : G.edgeSet) = ⟨d01.edge, d01.edge_mem⟩ :=
      Subtype.ext d01.edge_symm
    have h_ab_ac : Relation.EqvGen (ThreeFaceEdgeAdj P)
        ⟨d₀.edge, d₀.edge_mem⟩ ⟨d1.edge, d1.edge_mem⟩ := by
      rw [hd1_edge]
      exact Relation.EqvGen.rel _ _ (threeFaceEdgeAdj_of_threeFace_dart P hT1
        (x := d01) ⟨1, by rw [zpow_one]⟩)
    rcases he with h | h | h | h | h
    · have : e = ⟨d₀.edge, d₀.edge_mem⟩ := Subtype.ext h
      rw [this]; exact Relation.EqvGen.refl _
    · have : e = ⟨((P.facePerm ^ 2) d₀).edge, ((P.facePerm ^ 2) d₀).edge_mem⟩ := by
        apply Subtype.ext
        change e.1 = s(((P.facePerm ^ 2) d₀).fst, ((P.facePerm ^ 2) d₀).snd)
        rw [h, hst1.2.2.1, hst1.2.1]
      rw [this]
      exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
        (threeFaceEdgeAdj_of_threeFace_dart P hT1
          (x := (P.facePerm ^ 2) d₀) ⟨2, by norm_cast⟩))
    · have : e = ⟨((P.facePerm ^ 2) d1).edge, ((P.facePerm ^ 2) d1).edge_mem⟩ := by
        apply Subtype.ext
        change e.1 = s(((P.facePerm ^ 2) d1).fst, ((P.facePerm ^ 2) d1).snd)
        rw [h, hst2.2.2.1, hst2.2.1, hd1_snd]
      rw [this]
      exact (Relation.EqvGen.trans _ _ _ h_ab_ac (Relation.EqvGen.rel _ _
        (threeFaceEdgeAdj_of_threeFace_dart P hT2
          (x := (P.facePerm ^ 2) d1) ⟨2, by norm_cast⟩))).symm
    · have : e = ⟨d11.edge, d11.edge_mem⟩ := by
        apply Subtype.ext
        change e.1 = s(d11.fst, d11.snd)
        rw [h, hst2.1, hd1_fst]
      rw [this]
      exact (Relation.EqvGen.trans _ _ _ h_ab_ac (Relation.EqvGen.rel _ _
        (threeFaceEdgeAdj_of_threeFace_dart P hT2
          (x := d11) ⟨1, by rw [zpow_one]⟩))).symm
    · have : e = ⟨d1.edge, d1.edge_mem⟩ := by
        apply Subtype.ext
        change e.1 = s(d1.fst, d1.snd)
        rw [h, hd1_fst, hd1_snd]
      rw [this]; exact h_ab_ac.symm
  have hT_third_mem : ∀ x : G.Dart,
      x.fst ∈ ({a, b, c, d} : Finset V) → x.snd ∈ ({a, b, c, d} : Finset V) →
      (P.facePerm ^ 3) x = x →
      (P.facePerm x).fst ∈ ({a, b, c, d} : Finset V) := by
    intro x hxf hxs h3x
    have hstx := threeFace_step P h3x
    have hcn : (P.facePerm x).fst ∈ G.commonNeighbors x.fst x.snd := by
      rw [mem_commonNeighbors]
      have ha1 : G.Adj (P.facePerm x).fst x.fst := by
        rw [← hstx.1]; exact (P.facePerm x).adj
      have ha2 : G.Adj x.snd (P.facePerm x).fst := by
        rw [← hstx.2.2.1, ← hstx.2.1]; exact ((P.facePerm ^ 2) x).adj
      exact ⟨ha1.symm, ha2⟩
    exact commonNeighbors_subset_fourClique hpl hfree hScard hScl hxf hxs x.adj.ne hcn
  have hnot_T1 : ∀ {x y : G.Dart},
      (x.fst = b ∧ x.snd = a ∨ x.fst = a ∧ x.snd = d ∨ x.fst = d ∧ x.snd = b ∨
       x.fst = c ∧ x.snd = b ∨ x.fst = d ∧ x.snd = c ∨ x.fst = b ∧ x.snd = d) →
      P.facePerm.SameCycle x y → y ≠ d₀ ∧ y ≠ d01 ∧ y ≠ (P.facePerm ^ 2) d₀ := by
    intro x y hx hy
    have hy_not : ¬ (y = d₀ ∨ y = d01 ∨ y = (P.facePerm ^ 2) d₀) := by
      intro h_eq
      have hxy : P.facePerm.SameCycle d₀ x := by
        have : P.facePerm.SameCycle d₀ y := by
          rcases h_eq with rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, by rw [zpow_one]⟩
          · exact ⟨2, by norm_cast⟩
        exact this.trans hy.symm
      have hx_in := (sameCycle_threeFace_iff P hT1 x).mp hxy
      have hx_vals : (x.fst = a ∧ x.snd = b) ∨ (x.fst = c ∧ x.snd = a) ∨
          (x.fst = b ∧ x.snd = c) := by
        rcases hx_in with rfl | rfl | rfl
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, hst1.1⟩)
        · exact Or.inr (Or.inr ⟨hst1.2.2.1, hst1.2.1⟩)
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases hx_vals with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ <;>
        (rw [k1] at h1; rw [k2] at h2)
      all_goals first
        | exact hne_ab h1 | exact hne_ab h1.symm | exact hne_ab h2
        | exact hne_ac h1 | exact hne_ac h1.symm | exact hne_ac h2 | exact hne_ac h2.symm
        | exact hne_ad h1 | exact hne_ad h2
        | exact hne_bc h1 | exact hne_bc h1.symm | exact hne_bc h2.symm
        | exact hne_bd h1 | exact hne_bd h2
        | exact hne_cd h2
    exact ⟨fun h ↦ hy_not (Or.inl h), fun h ↦ hy_not (Or.inr (Or.inl h)),
      fun h ↦ hy_not (Or.inr (Or.inr h))⟩
  have hnot_T2 : ∀ {x y : G.Dart},
      (x.fst = b ∧ x.snd = a ∨ x.fst = a ∧ x.snd = d ∨ x.fst = d ∧ x.snd = b ∨
       x.fst = c ∧ x.snd = b ∨ x.fst = d ∧ x.snd = c ∨ x.fst = b ∧ x.snd = d) →
      P.facePerm.SameCycle x y → y ≠ d1 ∧ y ≠ d11 ∧ y ≠ (P.facePerm ^ 2) d1 := by
    intro x y hx hy
    have hy_not : ¬ (y = d1 ∨ y = d11 ∨ y = (P.facePerm ^ 2) d1) := by
      intro h_eq
      have hxy : P.facePerm.SameCycle d1 x := by
        have : P.facePerm.SameCycle d1 y := by
          rcases h_eq with rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, by rw [zpow_one]⟩
          · exact ⟨2, by norm_cast⟩
        exact this.trans hy.symm
      have hx_in := (sameCycle_threeFace_iff P hT2 x).mp hxy
      have hx_vals : (x.fst = a ∧ x.snd = c) ∨ (x.fst = d ∧ x.snd = a) ∨
          (x.fst = c ∧ x.snd = d) := by
        rcases hx_in with rfl | rfl | rfl
        · exact Or.inl ⟨hd1_fst, hd1_snd⟩
        · exact Or.inr (Or.inl ⟨rfl, hst2.1.trans hd1_fst⟩)
        · exact Or.inr (Or.inr ⟨hst2.2.2.1.trans hd1_snd, hst2.2.1⟩)
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases hx_vals with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ <;>
        (rw [k1] at h1; rw [k2] at h2)
      all_goals first
        | exact hne_ab h1 | exact hne_ab h2
        | exact hne_ac h1 | exact hne_ac h1.symm | exact hne_ac h2
        | exact hne_ad h1 | exact hne_ad h1.symm | exact hne_ad h2 | exact hne_ad h2.symm
        | exact hne_bc h1.symm
        | exact hne_bd h1.symm | exact hne_bd h2.symm
        | exact hne_cd h1 | exact hne_cd h2
    exact ⟨fun h ↦ hy_not (Or.inl h), fun h ↦ hy_not (Or.inr (Or.inl h)),
      fun h ↦ hy_not (Or.inr (Or.inr h))⟩
  let d_db : G.Dart := ⟨(d, b), hbd.symm⟩
  let d_bd : G.Dart := ⟨(b, d), hbd⟩
  let d_ba : G.Dart := ⟨(b, a), hab.symm⟩
  let d_ad : G.Dart := ⟨(a, d), hda.symm⟩
  let d_cb : G.Dart := ⟨(c, b), hbc.symm⟩
  let d_dc : G.Dart := ⟨(d, c), hcd.symm⟩
  have hT3_of : ∀ x : G.Dart,
      ((x.fst = b ∧ x.snd = a) ∨ (x.fst = a ∧ x.snd = d) ∨ (x.fst = d ∧ x.snd = b)) →
      (P.facePerm ^ 3) x = x →
      P.facePerm.SameCycle x d_db ∧ P.facePerm d_db = d_ad ∧ P.facePerm d_ad = d_ba ∧
        P.facePerm d_ba = d_db := by
    intro x hx h3x
    have hstx := threeFace_step P h3x
    have hxf : x.fst ∈ ({a, b, c, d} : Finset V) := by
      rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
    have hxs : x.snd ∈ ({a, b, c, d} : Finset V) := by
      rcases hx with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp [h2]
    have hx_third := hT_third_mem x hxf hxs h3x
    have hne1 : (P.facePerm x).fst ≠ x.fst := by
      have h := (P.facePerm x).adj; rw [hstx.1] at h; exact h.ne
    have hne2 : (P.facePerm x).fst ≠ x.snd := by
      have h := ((P.facePerm ^ 2) x).adj; rw [hstx.2.1, hstx.2.2.1] at h; exact h.ne.symm
    have hx_spec : (x.fst = b ∧ x.snd = a ∨ x.fst = a ∧ x.snd = d ∨ x.fst = d ∧ x.snd = b ∨
        x.fst = c ∧ x.snd = b ∨ x.fst = d ∧ x.snd = c ∨ x.fst = b ∧ x.snd = d) := by
      rcases hx with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx_third
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hw : (P.facePerm x).fst = d := by
        rcases hx_third with h | h | h | h
        · exact (hne2 (h.trans h2.symm)).elim
        · exact (hne1 (h.trans h1.symm)).elim
        · exfalso
          have h2x : (P.facePerm ^ 2) x = d1 := dart_eq_of_fst_snd
            (hstx.2.2.1.trans (h2.trans hd1_fst.symm)) (hstx.2.1.trans (h.trans hd1_snd.symm))
          exact (hnot_T2 hx_spec ⟨2, by norm_cast⟩).1 h2x
        · exact h
      have hx_eq : x = d_ba := dart_eq_of_fst_snd h1 h2
      have hfx : P.facePerm x = d_db := dart_eq_of_fst_snd hw (hstx.1.trans h1)
      have h2x : (P.facePerm ^ 2) x = d_ad := dart_eq_of_fst_snd
        (hstx.2.2.1.trans h2) (hstx.2.1.trans hw)
      have hp1 : P.facePerm d_ba = d_db := hx_eq ▸ hfx
      have hp2 : P.facePerm d_db = d_ad := by
        rw [← hfx, ← h2x, pow_two, Perm.mul_apply]
      have hp3 : P.facePerm d_ad = d_ba := by
        rw [← h2x, ← hx_eq]; exact hstx.2.2.2.1
      exact ⟨⟨1, zpow_one P.facePerm ▸ hfx⟩, hp2, hp3, hp1⟩
    · have hw : (P.facePerm x).fst = b := by
        rcases hx_third with h | h | h | h
        · exact (hne1 (h.trans h1.symm)).elim
        · exact h
        · exfalso
          have h1x : P.facePerm x = d01 :=
            dart_eq_of_fst_snd h (hstx.1.trans (h1.trans hst1.1.symm))
          exact (hnot_T1 hx_spec ⟨1, by simp⟩).2.1 h1x
        · exact (hne2 (h.trans h2.symm)).elim
      have hx_eq : x = d_ad := dart_eq_of_fst_snd h1 h2
      have hfx : P.facePerm x = d_ba := dart_eq_of_fst_snd hw (hstx.1.trans h1)
      have h2x : (P.facePerm ^ 2) x = d_db := dart_eq_of_fst_snd
        (hstx.2.2.1.trans h2) (hstx.2.1.trans hw)
      have hp1 : P.facePerm d_ad = d_ba := hx_eq ▸ hfx
      have hp2 : P.facePerm d_ba = d_db := by
        rw [← hfx, ← h2x, pow_two, Perm.mul_apply]
      have hp3 : P.facePerm d_db = d_ad := by
        rw [← h2x, ← hx_eq]; exact hstx.2.2.2.1
      exact ⟨⟨2, by exact_mod_cast h2x⟩, hp3, hp1, hp2⟩
    · have hw : (P.facePerm x).fst = a := by
        rcases hx_third with h | h | h | h
        · exact h
        · exact (hne2 (h.trans h2.symm)).elim
        · exfalso
          have h1x : P.facePerm x = (P.facePerm ^ 2) d1 := dart_eq_of_fst_snd
            (h.trans (hst2.2.2.1.trans hd1_snd).symm) (hstx.1.trans (h1.trans hst2.2.1.symm))
          exact (hnot_T2 hx_spec ⟨1, by simp⟩).2.2 h1x
        · exact (hne1 (h.trans h1.symm)).elim
      have hx_eq : x = d_db := dart_eq_of_fst_snd h1 h2
      have hfx : P.facePerm x = d_ad := dart_eq_of_fst_snd hw (hstx.1.trans h1)
      have h2x : (P.facePerm ^ 2) x = d_ba := dart_eq_of_fst_snd
        (hstx.2.2.1.trans h2) (hstx.2.1.trans hw)
      have hp1 : P.facePerm d_db = d_ad := hx_eq ▸ hfx
      have hp2 : P.facePerm d_ad = d_ba := by
        rw [← hfx, ← h2x, pow_two, Perm.mul_apply]
      have hp3 : P.facePerm d_ba = d_db := by
        rw [← h2x, ← hx_eq]; exact hstx.2.2.2.1
      exact ⟨hx_eq ▸ ⟨0, rfl⟩, hp1, hp2, hp3⟩
  have hT4_of : ∀ x : G.Dart,
      ((x.fst = c ∧ x.snd = b) ∨ (x.fst = d ∧ x.snd = c) ∨ (x.fst = b ∧ x.snd = d)) →
      (P.facePerm ^ 3) x = x →
      P.facePerm.SameCycle x d_bd ∧ P.facePerm d_bd = d_cb ∧ P.facePerm d_cb = d_dc ∧
        P.facePerm d_dc = d_bd := by
    intro x hx h3x
    have hstx := threeFace_step P h3x
    have hxf : x.fst ∈ ({a, b, c, d} : Finset V) := by
      rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
    have hxs : x.snd ∈ ({a, b, c, d} : Finset V) := by
      rcases hx with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp [h2]
    have hx_third := hT_third_mem x hxf hxs h3x
    have hne1 : (P.facePerm x).fst ≠ x.fst := by
      have h := (P.facePerm x).adj; rw [hstx.1] at h; exact h.ne
    have hne2 : (P.facePerm x).fst ≠ x.snd := by
      have h := ((P.facePerm ^ 2) x).adj; rw [hstx.2.1, hstx.2.2.1] at h; exact h.ne.symm
    have hx_spec : (x.fst = b ∧ x.snd = a ∨ x.fst = a ∧ x.snd = d ∨ x.fst = d ∧ x.snd = b ∨
        x.fst = c ∧ x.snd = b ∨ x.fst = d ∧ x.snd = c ∨ x.fst = b ∧ x.snd = d) := by
      rcases hx with h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx_third
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hw : (P.facePerm x).fst = d := by
        rcases hx_third with h | h | h | h
        · exfalso
          have h1x : P.facePerm x = d1 := dart_eq_of_fst_snd
            (h.trans hd1_fst.symm) (hstx.1.trans (h1.trans hd1_snd.symm))
          exact (hnot_T2 hx_spec ⟨1, by simp⟩).1 h1x
        · exact (hne2 (h.trans h2.symm)).elim
        · exact (hne1 (h.trans h1.symm)).elim
        · exact h
      have hx_eq : x = d_cb := dart_eq_of_fst_snd h1 h2
      have hfx : P.facePerm x = d_dc := dart_eq_of_fst_snd hw (hstx.1.trans h1)
      have h2x : (P.facePerm ^ 2) x = d_bd := dart_eq_of_fst_snd
        (hstx.2.2.1.trans h2) (hstx.2.1.trans hw)
      have hp1 : P.facePerm d_cb = d_dc := hx_eq ▸ hfx
      have hp2 : P.facePerm d_dc = d_bd := by
        rw [← hfx, ← h2x, pow_two, Perm.mul_apply]
      have hp3 : P.facePerm d_bd = d_cb := by
        rw [← h2x, ← hx_eq]; exact hstx.2.2.2.1
      exact ⟨⟨2, by exact_mod_cast h2x⟩, hp3, hp1, hp2⟩
    · have hw : (P.facePerm x).fst = b := by
        rcases hx_third with h | h | h | h
        · exfalso
          have h2x : (P.facePerm ^ 2) x = d01 := dart_eq_of_fst_snd
            (hstx.2.2.1.trans h2) (hstx.2.1.trans (h.trans hst1.1.symm))
          exact (hnot_T1 hx_spec ⟨2, by norm_cast⟩).2.1 h2x
        · exact h
        · exact (hne2 (h.trans h2.symm)).elim
        · exact (hne1 (h.trans h1.symm)).elim
      have hx_eq : x = d_dc := dart_eq_of_fst_snd h1 h2
      have hfx : P.facePerm x = d_bd := dart_eq_of_fst_snd hw (hstx.1.trans h1)
      have h2x : (P.facePerm ^ 2) x = d_cb := dart_eq_of_fst_snd
        (hstx.2.2.1.trans h2) (hstx.2.1.trans hw)
      have hp1 : P.facePerm d_dc = d_bd := hx_eq ▸ hfx
      have hp2 : P.facePerm d_bd = d_cb := by
        rw [← hfx, ← h2x, pow_two, Perm.mul_apply]
      have hp3 : P.facePerm d_cb = d_dc := by
        rw [← h2x, ← hx_eq]; exact hstx.2.2.2.1
      exact ⟨⟨1, zpow_one P.facePerm ▸ hfx⟩, hp2, hp3, hp1⟩
    · have hw : (P.facePerm x).fst = c := by
        rcases hx_third with h | h | h | h
        · exfalso
          have h1x : P.facePerm x = d₀ := dart_eq_of_fst_snd h (hstx.1.trans h1)
          exact (hnot_T1 hx_spec ⟨1, by simp⟩).1 h1x
        · exact (hne1 (h.trans h1.symm)).elim
        · exact h
        · exact (hne2 (h.trans h2.symm)).elim
      have hx_eq : x = d_bd := dart_eq_of_fst_snd h1 h2
      have hfx : P.facePerm x = d_cb := dart_eq_of_fst_snd hw (hstx.1.trans h1)
      have h2x : (P.facePerm ^ 2) x = d_dc := dart_eq_of_fst_snd
        (hstx.2.2.1.trans h2) (hstx.2.1.trans hw)
      have hp1 : P.facePerm d_bd = d_cb := hx_eq ▸ hfx
      have hp2 : P.facePerm d_cb = d_dc := by
        rw [← hfx, ← h2x, pow_two, Perm.mul_apply]
      have hp3 : P.facePerm d_dc = d_bd := by
        rw [← h2x, ← hx_eq]; exact hstx.2.2.2.1
      exact ⟨hx_eq ▸ ⟨0, rfl⟩, hp1, hp2, hp3⟩
  have hnot_both : ¬ ((P.facePerm ^ 3) d_db = d_db ∧ (P.facePerm ^ 3) d_bd = d_bd) := by
    rintro ⟨h3, h4⟩
    obtain ⟨_, h3a, h3b, h3c⟩ := hT3_of d_db (Or.inr (Or.inr ⟨rfl, rfl⟩)) h3
    obtain ⟨_, h4a, h4b, h4c⟩ := hT4_of d_bd (Or.inr (Or.inr ⟨rfl, rfl⟩)) h4
    have hrot_eq : ∀ u v : G.Dart, P.facePerm u = v → P.rot u = v.symm := fun u v h ↦ by
      rw [← h, rot_eq_facePerm_symm]
    have ha_cl : ∀ w : V, G.Adj a w → w ∈ ({a, b, c, d} : Set V) := fun w hw ↦ by
      have ha_d0 : P.rot d₀ = d1 := hst1.2.2.2.2.1
      have ha_d1 : P.rot d1 = d11.symm := hst2.2.2.2.2.1
      have hba_symm : d_ba.symm = d₀ := dart_eq_of_fst_snd rfl rfl
      have hd11_symm : d11.symm = d_ad := dart_eq_of_fst_snd (hst2.1.trans hd1_fst) rfl
      have ha_ad : P.rot d11.symm = d₀ := by
        rw [hd11_symm, ← hba_symm]
        exact hrot_eq d_ad d_ba h3b
      have hw' := adj_subset_triple_of_rot_threeCycle P ha_d0 ha_d1 ha_ad hw
      rcases hw' with h | h | h
      · rw [h]; exact Or.inr (Or.inl rfl)
      · rw [h, hd1_snd]; exact Or.inr (Or.inr (Or.inl rfl))
      · rw [h]; exact Or.inr (Or.inr (Or.inr rfl))
    have hb_cl : ∀ w : V, G.Adj b w → w ∈ ({a, b, c, d} : Set V) := fun w hw ↦ by
      have hb_2 : P.rot ((P.facePerm ^ 2) d₀) = d₀.symm := hst1.2.2.2.2.2.2
      have h2_eq : (P.facePerm ^ 2) d₀ = ⟨(b, c), hbc⟩ := dart_eq_of_fst_snd hst1.2.2.1 hst1.2.1
      have hd0_symm : d₀.symm = d_ba := dart_eq_of_fst_snd rfl rfl
      have hdb_symm : d_db.symm = d_bd := dart_eq_of_fst_snd rfl rfl
      have hcb_symm : d_cb.symm = ⟨(b, c), hbc⟩ := dart_eq_of_fst_snd rfl rfl
      have hb_bc : P.rot ⟨(b, c), hbc⟩ = d_ba := by
        rw [← h2_eq, ← hd0_symm]; exact hb_2
      have hb_ba : P.rot d_ba = d_bd := by
        rw [← hdb_symm]; exact hrot_eq d_ba d_db h3c
      have hb_bd : P.rot d_bd = ⟨(b, c), hbc⟩ := by
        rw [← hcb_symm]; exact hrot_eq d_bd d_cb h4a
      have hw' := adj_subset_triple_of_rot_threeCycle P hb_bc hb_ba hb_bd hw
      rcases hw' with h | h | h <;> simp [h, d_ba, d_bd]
    have hc_cl : ∀ w : V, G.Adj c w → w ∈ ({a, b, c, d} : Set V) := fun w hw ↦ by
      have hc_01 : P.rot d01 = ((P.facePerm ^ 2) d₀).symm := hst1.2.2.2.2.2.1
      have h01_eq : d01 = ⟨(c, a), hca⟩ := dart_eq_of_fst_snd rfl hst1.1
      have h20_symm : ((P.facePerm ^ 2) d₀).symm = d_cb :=
        dart_eq_of_fst_snd hst1.2.1 hst1.2.2.1
      have hdc_symm : d_dc.symm = ⟨(c, d), hcd⟩ := dart_eq_of_fst_snd rfl rfl
      have hd1_symm : d1.symm = ⟨(c, a), hca⟩ := (Dart.symm_symm d01).trans h01_eq
      have h21_eq : (P.facePerm ^ 2) d1 = ⟨(c, d), hcd⟩ :=
        dart_eq_of_fst_snd (hst2.2.2.1.trans hd1_snd) hst2.2.1
      have hc_ca : P.rot ⟨(c, a), hca⟩ = d_cb := by
        rw [← h01_eq, ← h20_symm]; exact hc_01
      have hc_cb : P.rot d_cb = ⟨(c, d), hcd⟩ := by
        rw [← hdc_symm]; exact hrot_eq d_cb d_dc h4b
      have hc_cd : P.rot ⟨(c, d), hcd⟩ = ⟨(c, a), hca⟩ := by
        rw [← h21_eq, ← hd1_symm]; exact hst2.2.2.2.2.2.2
      have hw' := adj_subset_triple_of_rot_threeCycle P hc_ca hc_cb hc_cd hw
      rcases hw' with h | h | h <;> simp [h, d_cb]
    have hd_cl : ∀ w : V, G.Adj d w → w ∈ ({a, b, c, d} : Set V) := fun w hw ↦ by
      have hd_11 : P.rot d11 = ((P.facePerm ^ 2) d1).symm := hst2.2.2.2.2.2.1
      have h11_eq : d11 = ⟨(d, a), hda⟩ := dart_eq_of_fst_snd rfl (hst2.1.trans hd1_fst)
      have h21_symm : ((P.facePerm ^ 2) d1).symm = d_dc :=
        dart_eq_of_fst_snd hst2.2.1 (hst2.2.2.1.trans hd1_snd)
      have hbd_symm : d_bd.symm = d_db := dart_eq_of_fst_snd rfl rfl
      have had_symm : d_ad.symm = ⟨(d, a), hda⟩ := dart_eq_of_fst_snd rfl rfl
      have hd_da : P.rot ⟨(d, a), hda⟩ = d_dc := by
        rw [← h11_eq, ← h21_symm]; exact hd_11
      have hd_dc : P.rot d_dc = d_db := by
        rw [← hbd_symm]; exact hrot_eq d_dc d_bd h4c
      have hd_db : P.rot d_db = ⟨(d, a), hda⟩ := by
        rw [← had_symm]; exact hrot_eq d_db d_ad h3a
      have hw' := adj_subset_triple_of_rot_threeCycle P hd_da hd_dc hd_db hw
      rcases hw' with h | h | h <;> simp [h, d_dc, d_db]
    have hclosed : ∀ u ∈ ({a, b, c, d} : Set V), ∀ w : V, G.Adj u w →
        w ∈ ({a, b, c, d} : Set V) := by
      intro u hu w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact ha_cl w hw
      · exact hb_cl w hw
      · exact hc_cl w hw
      · exact hd_cl w hw
    exact not_connected_of_closed_four hV hclosed (h2.connected (by decide))
  have hper_cycle : ∀ {u v : G.Dart}, P.facePerm.SameCycle u v →
      (P.facePerm ^ 3) u = u → (P.facePerm ^ 3) v = v := by
    intro u v ⟨k, hk⟩ hu
    rw [← hk]
    calc (P.facePerm ^ 3) ((P.facePerm ^ k) u)
        = (P.facePerm ^ (3 : ℤ)) ((P.facePerm ^ k) u) := by norm_cast
      _ = (P.facePerm ^ k) ((P.facePerm ^ (3 : ℤ)) u) := by
          rw [← Perm.mul_apply, ← Perm.mul_apply, ← zpow_add, ← zpow_add, add_comm]
      _ = (P.facePerm ^ k) u := by norm_cast; rw [hu]
  refine ⟨hne_ab, hne_ac, hne_ad, hne_bc, hne_bd, hne_cd, hab, hbc, hcd, hda, hac, hbd, ?_⟩
  by_cases hdb : (P.facePerm ^ 3) d_db = d_db
  · right
    have hnot_bd : (P.facePerm ^ 3) d_bd ≠ d_bd := fun h ↦ hnot_both ⟨hdb, h⟩
    have hsix : ∀ e : G.edgeSet, TriangularBlock.ofEdge P e = B ↔
        e.1 = s(a, b) ∨ e.1 = s(b, c) ∨ e.1 = s(c, d) ∨ e.1 = s(d, a) ∨
          e.1 = s(a, c) ∨ e.1 = s(b, d) := by
      intro e
      refine ⟨hall_in_S e, fun he ↦ ?_⟩
      rcases he with h | h | h | h | h | h
      · exact hfive_in_B e (Or.inl h)
      · exact hfive_in_B e (Or.inr (Or.inl h))
      · exact hfive_in_B e (Or.inr (Or.inr (Or.inl h)))
      · exact hfive_in_B e (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact hfive_in_B e (Or.inr (Or.inr (Or.inr (Or.inr h))))
      · obtain ⟨_, h3a, h3b, _⟩ := hT3_of d_db (Or.inr (Or.inr ⟨rfl, rfl⟩)) hdb
        have h_db_ba : ThreeFaceEdgeAdj P ⟨d_db.edge, d_db.edge_mem⟩
            ⟨d_ba.edge, d_ba.edge_mem⟩ :=
          threeFaceEdgeAdj_of_threeFace_dart P hdb
            ⟨2, by norm_cast; rw [pow_two, Perm.mul_apply, h3a, h3b]⟩
        have hba_B : TriangularBlock.ofEdge P ⟨d_ba.edge, d_ba.edge_mem⟩ = B :=
          hfive_in_B _ (Or.inl Sym2.eq_swap)
        have he_eq : e = ⟨d_db.edge, d_db.edge_mem⟩ :=
          Subtype.ext (h.trans Sym2.eq_swap)
        rw [he_eq, ← hba_B, triangularBlock_ofEdge_eq_iff]
        exact Relation.EqvGen.rel _ _ h_db_ba
    refine ⟨hsix, {d_bd, d_cb, d_dc}, ?_, ?_⟩
    · have h12 : d_bd ≠ d_cb := fun h ↦
        hne_bc (by have heq : d_bd.fst = d_cb.fst := congrArg (fun x : G.Dart ↦ x.fst) h; exact heq)
      have h13 : d_bd ≠ d_dc := fun h ↦
        hne_bd (by have heq : d_bd.fst = d_dc.fst := congrArg (fun x : G.Dart ↦ x.fst) h; exact heq)
      have h23 : d_cb ≠ d_dc := fun h ↦
        hne_cd (by have heq : d_cb.fst = d_dc.fst := congrArg (fun x : G.Dart ↦ x.fst) h; exact heq)
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · rw [TriangularBlock.ofDart_apply]
        refine ⟨(hsix _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), hnot_bd⟩
      · rw [TriangularBlock.ofDart_apply]
        refine ⟨(hsix _).mpr (Or.inr (Or.inl Sym2.eq_swap)), fun h ↦ ?_⟩
        obtain ⟨hcyc, _⟩ := hT4_of d_cb (Or.inl ⟨rfl, rfl⟩) h
        exact hnot_bd (hper_cycle hcyc h)
      · rw [TriangularBlock.ofDart_apply]
        refine ⟨(hsix _).mpr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))), fun h ↦ ?_⟩
        obtain ⟨hcyc, _⟩ := hT4_of d_dc (Or.inr (Or.inl ⟨rfl, rfl⟩)) h
        exact hnot_bd (hper_cycle hcyc h)
  · by_cases hbd3 : (P.facePerm ^ 3) d_bd = d_bd
    · right
      have hsix : ∀ e : G.edgeSet, TriangularBlock.ofEdge P e = B ↔
          e.1 = s(a, b) ∨ e.1 = s(b, c) ∨ e.1 = s(c, d) ∨ e.1 = s(d, a) ∨
            e.1 = s(a, c) ∨ e.1 = s(b, d) := by
        intro e
        refine ⟨hall_in_S e, fun he ↦ ?_⟩
        rcases he with h | h | h | h | h | h
        · exact hfive_in_B e (Or.inl h)
        · exact hfive_in_B e (Or.inr (Or.inl h))
        · exact hfive_in_B e (Or.inr (Or.inr (Or.inl h)))
        · exact hfive_in_B e (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact hfive_in_B e (Or.inr (Or.inr (Or.inr (Or.inr h))))
        · obtain ⟨_, h4a, _⟩ := hT4_of d_bd (Or.inr (Or.inr ⟨rfl, rfl⟩)) hbd3
          have h_bd_cb : ThreeFaceEdgeAdj P ⟨d_bd.edge, d_bd.edge_mem⟩
              ⟨d_cb.edge, d_cb.edge_mem⟩ :=
            threeFaceEdgeAdj_of_threeFace_dart P hbd3 ⟨1, zpow_one P.facePerm ▸ h4a⟩
          have hcb_B : TriangularBlock.ofEdge P ⟨d_cb.edge, d_cb.edge_mem⟩ = B :=
            hfive_in_B _ (Or.inr (Or.inl Sym2.eq_swap))
          have he_eq : e = ⟨d_bd.edge, d_bd.edge_mem⟩ := Subtype.ext h
          rw [he_eq, ← hcb_B, triangularBlock_ofEdge_eq_iff]
          exact Relation.EqvGen.rel _ _ h_bd_cb
      refine ⟨hsix, {d_db, d_ba, d_ad}, ?_, ?_⟩
      · have h12 : d_db ≠ d_ba := fun h ↦
          hne_bd.symm
            (by have heq : d_db.fst = d_ba.fst := congrArg (fun x : G.Dart ↦ x.fst) h; exact heq)
        have h13 : d_db ≠ d_ad := fun h ↦
          hne_ad.symm
            (by have heq : d_db.fst = d_ad.fst := congrArg (fun x : G.Dart ↦ x.fst) h; exact heq)
        have h23 : d_ba ≠ d_ad := fun h ↦
          hne_ab.symm
            (by have heq : d_ba.fst = d_ad.fst := congrArg (fun x : G.Dart ↦ x.fst) h; exact heq)
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · rw [TriangularBlock.ofDart_apply]
          refine ⟨(hsix _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))), hdb⟩
        · rw [TriangularBlock.ofDart_apply]
          refine ⟨(hsix _).mpr (Or.inl Sym2.eq_swap), fun h ↦ ?_⟩
          obtain ⟨hcyc, _⟩ := hT3_of d_ba (Or.inl ⟨rfl, rfl⟩) h
          exact hdb (hper_cycle hcyc h)
        · rw [TriangularBlock.ofDart_apply]
          refine ⟨(hsix _).mpr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))), fun h ↦ ?_⟩
          obtain ⟨hcyc, _⟩ := hT3_of d_ad (Or.inr (Or.inl ⟨rfl, rfl⟩)) h
          exact hdb (hper_cycle hcyc h)
    · left
      have hno3_ext : ∀ x : G.Dart, (x.fst = b ∧ x.snd = a) ∨ (x.fst = c ∧ x.snd = b) ∨
          (x.fst = a ∧ x.snd = d) ∨ (x.fst = d ∧ x.snd = c) → (P.facePerm ^ 3) x ≠ x := by
        intro x hx h3x
        rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · obtain ⟨hcyc, _⟩ := hT3_of x (Or.inl ⟨h1, h2⟩) h3x
          exact hdb (hper_cycle hcyc h3x)
        · obtain ⟨hcyc, _⟩ := hT4_of x (Or.inl ⟨h1, h2⟩) h3x
          exact hbd3 (hper_cycle hcyc h3x)
        · obtain ⟨hcyc, _⟩ := hT3_of x (Or.inr (Or.inl ⟨h1, h2⟩)) h3x
          exact hdb (hper_cycle hcyc h3x)
        · obtain ⟨hcyc, _⟩ := hT4_of x (Or.inr (Or.inl ⟨h1, h2⟩)) h3x
          exact hbd3 (hper_cycle hcyc h3x)
      have hbd_not_B : TriangularBlock.ofEdge P ⟨s(b, d), hbd⟩ ≠ B := by
        intro hmem
        have hmem' : TriangularBlock.ofEdge P ⟨s(b, d), hbd⟩ =
            TriangularBlock.ofEdge P ⟨d₀.edge, d₀.edge_mem⟩ := by
          rw [← TriangularBlock.ofDart_apply]; exact hmem
        have heqv := (triangularBlock_ofEdge_eq_iff P ⟨s(b, d), hbd⟩
          ⟨d₀.edge, d₀.edge_mem⟩).mp hmem'
        have hstep : ∀ {e₁ e₂ : G.edgeSet}, ThreeFaceEdgeAdj P e₁ e₂ →
            e₁.1 = s(b, d) → False := by
          intro e₁ e₂ hadj he1
          obtain ⟨d₁, _, hd₁e, _, h3₁, _⟩ := (threeFaceEdgeAdj_iff P _ _).mp hadj
          rw [he1] at hd₁e
          rcases Sym2.eq_iff.mp hd₁e with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hbd3 (by
              have : d₁ = d_bd := dart_eq_of_fst_snd h1 h2
              rwa [← this])
          · exact hdb (by
              have : d₁ = d_db := dart_eq_of_fst_snd h1 h2
              rwa [← this])
        have heqv_iff : ∀ {e₁ e₂ : G.edgeSet}, Relation.EqvGen (ThreeFaceEdgeAdj P) e₁ e₂ →
            (e₁.1 = s(b, d) ↔ e₂.1 = s(b, d)) := by
          intro e₁ e₂ hr
          induction hr with
          | rel _ _ h =>
            exact ⟨fun h1 ↦ (hstep h h1).elim,
              fun h2 ↦ (hstep (threeFaceEdgeAdj_symm P h) h2).elim⟩
          | refl => exact Iff.rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
        have hd0_eq := (heqv_iff heqv).mp rfl
        have : a ∈ s(b, d) := hd0_eq ▸ Sym2.mem_mk_left a b
        simp only [Sym2.mem_iff] at this
        rcases this with h | h
        · exact hne_ab h
        · exact hne_ad h
      refine ⟨fun e ↦ ⟨fun he ↦ ?_, hfive_in_B e⟩, hno3_ext⟩
      rcases hall_in_S e he with h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · exfalso
        have : e = ⟨s(b, d), hbd⟩ := Subtype.ext h
        exact hbd_not_B (this ▸ he)

end TwoFaceBlock

end Papers.arxiv_2604_25829
