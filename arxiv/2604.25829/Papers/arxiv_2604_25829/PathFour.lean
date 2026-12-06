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
public import Papers.arxiv_2604_25829.PathFourSeven

import PaperLib.Combinatorics.StructuralDecomposition.Cograph
import PaperLib.Combinatorics.StructuralDecomposition.EulerFormula
import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Induced Planar Turán Number of $P_4$ (`Theorem \ref{P_4}`)

Completes Section 3 (`Theorem \ref{P_4}`, `main.tex:303-310, 602-767`) of `arXiv:2604.25829`
under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`):
* `pathFour_twin_neighborhood_of_maxDegree` (`main.tex:722-725`): in a planar
  $P_4^{\mathrm{ind}}$-free graph with minimum degree at least `3` and a maximum-degree vertex `u`
  of degree at least `5`, any non-neighbor `v ≠ u` sharing a neighbor with `u` satisfies
  `G.neighborSet v = G.neighborSet u`.
* `outerplanar_pathFour_free_ncard_edgeSet_le` (`main.tex:750-766`): every finite outerplanar
  $P_4^{\mathrm{ind}}$-free graph on `m ≥ 1` vertices has at most `5 * (m - 1) / 3` edges.
* `ncard_edgeSet_pathFour_free_le`: every finite topologically planar $P_4^{\mathrm{ind}}$-free
  graph on `n ≥ 7` vertices has at most `8 * (n - 2) / 3 + 1` edges.
* `inducedPlanarExtremalNumber_pathFour_of_seven_le` and `inducedPlanarExtremalNumber_pathFour`:
  exact value of $\mathrm{ex}_{\mathcal{P}}(n, P_4^{\mathrm{ind}})$ for all `3 ≤ n`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2604.25829):
* Lines 303–310 (`Theorem \ref{P_4}`), 709–767 (`n ≥ 8` upper-bound proof):
  `pathFour_twin_neighborhood_of_maxDegree`, `outerplanar_pathFour_free_ncard_edgeSet_le`,
  `ncard_edgeSet_pathFour_free_le`, `inducedPlanarExtremalNumber_pathFour_of_seven_le`,
  `inducedPlanarExtremalNumber_pathFour`.

## Formalization notes

None in the compiled statement of `Theorem \ref{P_4}`. (In Case 2 at `main.tex:758`, `G \ u` need
not be connected when `d(u) = n - 1`, which is handled cleanly via disconnected outerplanar
splitting in `outerplanar_pathFour_free_ncard_edgeSet_le`.)
-/

public section

open SimpleGraph

namespace Papers.arxiv_2604_25829

section TwinNeighborhood

/-- **Case 1 twin-neighborhood lemma (`main.tex:722-725`)**: in a finite topologically planar
$P_4^{\mathrm{ind}}$-free graph `G` with minimum degree at least `3`, if `u` has maximum degree
`5 ≤ (G.neighborSet u).ncard` and `v ∉ insert u (G.neighborSet u)` shares a neighbor with `u`, then
`G.neighborSet v = G.neighborSet u`. -/
theorem pathFour_twin_neighborhood_of_maxDegree {V : Type*} [Finite V] {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) (hfree : G.IsInducedSubgraphFree (pathGraph 4))
    (hmin : ∀ x : V, 3 ≤ (G.neighborSet x).ncard) {u v : V}
    (hmax : ∀ x : V, (G.neighborSet x).ncard ≤ (G.neighborSet u).ncard)
    (hu5 : 5 ≤ (G.neighborSet u).ncard) (hvu : v ≠ u) (hnadj_uv : ¬ G.Adj u v)
    (hcommon : (G.neighborSet u ∩ G.neighborSet v).Nonempty) :
    G.neighborSet v = G.neighborSet u := by
  let L : Set V := G.neighborSet u ∩ G.neighborSet v
  have hp4 := isInducedSubgraphFree_pathFour_iff.mp hfree
  have hadj_u_diff : ∀ w ∈ L, ∀ x ∈ G.neighborSet u \ G.neighborSet v, G.Adj x w := by
    intro w ⟨huw, hvw⟩ x ⟨hux, hnvx⟩
    by_contra hnxw
    exact hp4 x u w v ⟨hux.symm, huw, hvw.symm, hnxw, fun hxv ↦ hnvx hxv.symm, hnadj_uv⟩
  have hadj_v_diff : ∀ w ∈ L, ∀ y ∈ G.neighborSet v \ G.neighborSet u, G.Adj y w := by
    intro w ⟨huw, hvw⟩ y ⟨hvy, hnuy⟩
    by_contra hnyw
    exact hp4 u w v y ⟨huw, hvw.symm, hvy, hnadj_uv, hnuy, fun hwy ↦ hnyw hwy.symm⟩
  have hL3 : 3 ≤ L.ncard := by
    by_contra hlt
    obtain ⟨w, hw⟩ := hcommon
    have hSub : ({u, v} ∪ (G.neighborSet u \ G.neighborSet v) ∪
        (G.neighborSet v \ G.neighborSet u)) ⊆ G.neighborSet w := by
      rintro z ((hzuv | hzu) | hzv)
      · rcases hzuv with rfl | rfl
        · exact hw.1.symm
        · exact hw.2.symm
      · exact (hadj_u_diff w hw z hzu).symm
      · exact (hadj_v_diff w hw z hzv).symm
    have hd1 : Disjoint ({u, v} : Set V) (G.neighborSet u \ G.neighborSet v) := by
      rw [Set.disjoint_left]
      intro z hzuv ⟨hzu, _⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hzuv
      rcases hzuv with rfl | rfl
      · exact G.loopless.irrefl z hzu
      · exact hnadj_uv hzu
    have hd2 : Disjoint ({u, v} ∪ (G.neighborSet u \ G.neighborSet v))
        (G.neighborSet v \ G.neighborSet u) := by
      rw [Set.disjoint_left]
      rintro z (hzuv | ⟨hzu, _⟩) ⟨hzv, hnzu⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hzuv
        rcases hzuv with rfl | rfl
        · exact hnadj_uv hzv.symm
        · exact G.loopless.irrefl z hzv
      · exact hnzu hzu
    have hcard_le := Set.ncard_le_ncard hSub (Set.toFinite _)
    rw [Set.ncard_union_eq hd2 (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hd1 (Set.toFinite _) (Set.toFinite _),
      Set.ncard_pair hvu.symm] at hcard_le
    have hu_split : (G.neighborSet u \ G.neighborSet v).ncard + L.ncard =
        (G.neighborSet u).ncard := by
      rw [← Set.ncard_union_eq Set.disjoint_sdiff_inter (Set.toFinite _) (Set.toFinite _),
        Set.sdiff_union_inter]
    have hv_split : (G.neighborSet v \ G.neighborSet u).ncard + L.ncard =
        (G.neighborSet v).ncard := by
      have hcomm : G.neighborSet v ∩ G.neighborSet u = L := Set.inter_comm _ _
      rw [← hcomm, ← Set.ncard_union_eq Set.disjoint_sdiff_inter (Set.toFinite _) (Set.toFinite _),
        Set.sdiff_union_inter]
    have hmin_v := hmin v
    have hmax_w := hmax w
    omega
  have hsub_uv : G.neighborSet u ⊆ G.neighborSet v := by
    intro x hux
    by_contra hnvx
    have hx_ne_u : x ≠ u := hux.ne.symm
    have hx_ne_v : x ≠ v := fun h ↦ hnadj_uv (h ▸ hux)
    have hA3 : ({x, u, v} : Set V).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hx_ne_u, hx_ne_v]), Set.ncard_pair hvu.symm]
    refine not_k33_of_join hpl hA3.ge hL3 ?_ ?_
    · rw [Set.disjoint_left]
      intro z hz ⟨hzu, hzv⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact hnvx hzv
      · exact G.loopless.irrefl z hzu
      · exact G.loopless.irrefl z hzv
    · intro z hz w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact hadj_u_diff w hw z ⟨hux, hnvx⟩
      · exact hw.1
      · exact hw.2
  have hsub_vu : G.neighborSet v ⊆ G.neighborSet u := by
    intro y hvy
    by_contra hnuy
    have hy_ne_v : y ≠ v := hvy.ne.symm
    have hy_ne_u : y ≠ u := fun h ↦ hnadj_uv (h ▸ hvy).symm
    have hA3 : ({y, u, v} : Set V).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hy_ne_u, hy_ne_v]), Set.ncard_pair hvu.symm]
    refine not_k33_of_join hpl hA3.ge hL3 ?_ ?_
    · rw [Set.disjoint_left]
      intro z hz ⟨hzu, hzv⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact hnuy hzu
      · exact G.loopless.irrefl z hzu
      · exact G.loopless.irrefl z hzv
    · intro z hz w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact hadj_v_diff w hw z ⟨hvy, hnuy⟩
      · exact hw.1
      · exact hw.2
  exact Set.Subset.antisymm hsub_vu hsub_uv

end TwinNeighborhood

section ComponentEdgeBound

/-- If every connected component `C` of a finite graph `F` has `C.ncard ≤ 3` and at most
`C.ncard - 1` induced edges, then `F.edgeSet.ncard ≤ 2 * Nat.card W / 3`. -/
private lemma ncard_edgeSet_le_two_mul_div_three_of_components :
    ∀ (m : ℕ) {W : Type*} [Finite W] {F : SimpleGraph W},
      Nat.card W = m →
      (∀ x : W,
        let C := (F.connectedComponentMk x).supp
        C.ncard ≤ 3 ∧ (F.induce C).edgeSet.ncard ≤ C.ncard - 1) →
      F.edgeSet.ncard ≤ 2 * m / 3 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro W _ F hm hcomp
    classical
    by_cases h0 : m = 0
    · subst h0
      have hfin : Finite W := ‹_›
      have : IsEmpty W := Nat.card_eq_zero.mp hm |>.resolve_right (not_infinite_iff_finite.mpr hfin)
      have hemp : F.edgeSet = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e _ ↦ by
        induction e using Sym2.ind with | _ a _ => exact isEmptyElim a
      simp [hemp]
    · have hpos : 0 < Nat.card W := by omega
      obtain ⟨x₀⟩ := (Nat.card_pos_iff.mp hpos).1
      let C : Set W := (F.connectedComponentMk x₀).supp
      have hx₀ : C.Nonempty := ⟨x₀, rfl⟩
      have hC_pos : 1 ≤ C.ncard := hx₀.ncard_pos
      have hcomp₀ : C.ncard ≤ 3 ∧ (F.induce C).edgeSet.ncard ≤ C.ncard - 1 := hcomp x₀
      obtain ⟨hC_le3, hC_edges⟩ := hcomp₀
      have hno : ∀ ⦃u v : W⦄, u ∈ C → v ∉ C → ¬ F.Adj u v := fun u v hu hv hadj ↦
        hv ((ConnectedComponent.sound hadj.reachable).symm.trans hu)
      have hsplit := ncard_edgeSet_eq_ncard_induce_add_of_no_cross (G := F) C hno
      have hun : C.ncard + Cᶜ.ncard = m := by
        rw [Set.ncard_add_ncard_compl, hm]
      have hrem_card : Nat.card ↥Cᶜ = m - C.ncard := by
        rw [Nat.card_coe_set_eq]; omega
      have hrem_lt : m - C.ncard < m := by omega
      have hrem_comp : ∀ y : ↥Cᶜ,
          let D := ((F.induce Cᶜ).connectedComponentMk y).supp
          D.ncard ≤ 3 ∧ ((F.induce Cᶜ).induce D).edgeSet.ncard ≤ D.ncard - 1 := by
        intro y
        let D : Set ↥Cᶜ := ((F.induce Cᶜ).connectedComponentMk y).supp
        let Cy : Set W := (F.connectedComponentMk y.1).supp
        have hCy_sub : Cy ⊆ Cᶜ := fun z hz hzC ↦
          y.2 (hz.symm.trans hzC)
        have himg : Subtype.val '' D = Cy := by
          ext z
          simp only [Set.mem_image, D, Cy, ConnectedComponent.mem_supp_iff]
          constructor
          · rintro ⟨⟨w, hw⟩, hrw, rfl⟩
            obtain ⟨p⟩ := ConnectedComponent.exact hrw
            exact ConnectedComponent.sound (p.map (Embedding.induce Cᶜ).toHom).reachable
          · intro hrz
            have hzc : z ∈ Cᶜ := hCy_sub hrz
            obtain ⟨p⟩ := ConnectedComponent.exact hrz
            have hp_stay : ∀ t ∈ p.support, t ∈ Cᶜ := fun t ht ↦
              hCy_sub (ConnectedComponent.sound (p.takeUntil t ht).reachable.symm |>.trans hrz)
            exact ⟨⟨z, hzc⟩, ConnectedComponent.sound (p.induce Cᶜ hp_stay).reachable, rfl⟩
        have hD_card : D.ncard = Cy.ncard := by
          rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
        let eIso : (F.induce Cᶜ).induce D ≃g F.induce Cy :=
          { toEquiv :=
              { toFun := fun ⟨z, hz⟩ ↦ ⟨z.1, himg ▸ ⟨z, hz, rfl⟩⟩
                invFun := fun ⟨w, hw⟩ ↦
                  ⟨⟨w, hCy_sub hw⟩, by
                    have hmem : w ∈ Subtype.val '' D := himg.symm ▸ hw
                    obtain ⟨z, hz, hzw⟩ := hmem
                    exact (Subtype.ext hzw : z = ⟨w, hCy_sub hw⟩) ▸ hz⟩
                left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
                right_inv := fun ⟨_, _⟩ ↦ rfl }
            map_rel_iff' := Iff.rfl }
        have hD_edges : ((F.induce Cᶜ).induce D).edgeSet.ncard = (F.induce Cy).edgeSet.ncard := by
          rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
          exact Nat.card_congr eIso.mapEdgeSet
        have hcy : Cy.ncard ≤ 3 ∧ (F.induce Cy).edgeSet.ncard ≤ Cy.ncard - 1 := hcomp y.1
        exact ⟨hD_card ▸ hcy.1, by rw [hD_edges, hD_card]; exact hcy.2⟩
      have hih := ih (m - C.ncard) hrem_lt hrem_card hrem_comp
      have hcases : C.ncard = 1 ∨ C.ncard = 2 ∨ C.ncard = 3 := by omega
      rcases hcases with hc | hc | hc <;> omega

private lemma exists_symmetric_join_of_cograph {W : Type*} [Finite W] [Nontrivial W]
    {G : SimpleGraph W} (hconn : G.Connected) (hco : G.IsCograph) :
    ∃ B : Set W, 1 ≤ B.ncard ∧ B.ncard ≤ Bᶜ.ncard ∧
      ∀ ⦃u v : W⦄, u ∈ B → v ∈ Bᶜ → G.Adj u v := by
  obtain ⟨A, hAne, hAcne, hall⟩ := exists_join_of_not_connected_compl
    (hco.not_connected_or_not_connected_compl.resolve_left (not_not.mpr hconn))
  rcases le_or_gt A.ncard Aᶜ.ncard with hle | hgt
  · exact ⟨A, hAne.ncard_pos, hle, hall⟩
  · refine ⟨Aᶜ, hAcne.ncard_pos, by rw [compl_compl]; exact hgt.le, fun u v hu hv ↦ ?_⟩
    rw [compl_compl] at hv
    exact (hall hv hu).symm

end ComponentEdgeBound

section OuterplanarCographs

universe u

private lemma outerplanar_five_cograph_le_six {W : Type*} [Finite W] {N : SimpleGraph W}
    (hcard : Nat.card W = 5) (hN : N.IsOuterplanar)
    (hfree : N.IsInducedSubgraphFree (pathGraph 4)) :
    N.edgeSet.ncard ≤ 6 := by
  have hle7 := hN.ncard_edgeSet_add_three_le (by omega)
  rw [hcard] at hle7
  by_contra hgt
  have hE7 : N.edgeSet.ncard = 7 := by omega
  let _ := Fintype.ofFinite W
  have hcardF : Fintype.card W = 5 := by rwa [← Nat.card_eq_fintype_card]
  have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hco : N.IsCograph := (isCograph_iff_isInducedSubgraphFree N).mpr hfree
  have hconn : N.Connected := by
    by_contra hnc
    obtain ⟨A, hAne, hAcne, hno⟩ := exists_cut_of_not_connected hnc
    have hA1 : 1 ≤ A.ncard := hAne.ncard_pos; have hAc1 : 1 ≤ Aᶜ.ncard := hAcne.ncard_pos
    have hsplit := ncard_edgeSet_eq_ncard_induce_add_of_no_cross A hno
    have h1 := ncard_edgeSet_le_choose_two (N.induce A)
    have h2 := ncard_edgeSet_le_choose_two (N.induce Aᶜ)
    rw [Nat.card_coe_set_eq] at h1 h2
    have hun : A.ncard + Aᶜ.ncard = 5 := by rw [Set.ncard_add_ncard_compl, hcard]
    have hc : Aᶜ.ncard = 5 - A.ncard := by omega
    rw [hc] at h2; have hA4 : A.ncard ≤ 4 := by omega
    interval_cases A.ncard <;> simp only [Nat.choose] at h1 h2 <;> omega
  obtain ⟨B, hB1, hBle, hall⟩ := exists_symmetric_join_of_cograph hconn hco
  have hun : B.ncard + Bᶜ.ncard = 5 := by rw [Set.ncard_add_ncard_compl, hcard]
  have hB2 : B.ncard ≤ 2 := by omega
  interval_cases hB : B.ncard
  · obtain ⟨c, hc⟩ := Set.ncard_eq_one.mp hB
    have hns : N.neighborSet c = ({c}ᶜ : Set W) := by
      ext w; exact ⟨fun h ↦ h.ne.symm, fun hw ↦ hall (hc ▸ rfl) (by simpa [hc] using hw)⟩
    let M := N.induce (N.neighborSet c)
    have hMcard : Nat.card ↥(N.neighborSet c) = 4 := by
      rw [Nat.card_coe_set_eq, hns, Set.ncard_compl, Set.ncard_singleton, hcard]
    have hME : M.edgeSet.ncard = 3 := by
      have hsp := ncard_edgeSet_eq_ncard_induce_compl_add_ncard N c
      have hce : (N.induce ({c}ᶜ : Set W)).edgeSet.ncard = M.edgeSet.ncard := by
        dsimp [M]; rw [hns]
      rw [hns, Set.ncard_compl, Set.ncard_singleton, hcard] at hsp; omega
    have hMac : M.IsAcyclic := hN.isAcyclic_induce_neighborSet c
    have hMconn : M.Connected :=
      (isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card.mpr ⟨hMac, by omega⟩).connected
    have : Nonempty ↥(N.neighborSet c) := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card _)).1
    have : Nontrivial ↥(N.neighborSet c) := by
      let _ := Fintype.ofFinite ↥(N.neighborSet c)
      rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card]; omega
    obtain ⟨U, hU1, hUle, hUall⟩ := exists_symmetric_join_of_cograph hMconn (hco.induce _)
    have hunU : U.ncard + Uᶜ.ncard = 4 := by rw [Set.ncard_add_ncard_compl, hMcard]
    have hU2 : U.ncard ≤ 2 := by omega
    interval_cases hU : U.ncard
    · obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hU
      have hA' : ({c, z.1} : Set W).ncard = 2 := Set.ncard_pair z.2.ne
      let T : Set W := Subtype.val '' ({z}ᶜ : Set ↥(N.neighborSet c))
      have hTcard : T.ncard = 3 := by
        rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_compl,
          Set.ncard_singleton, hMcard]
      refine not_k23_of_join hN hA'.ge hTcard.ge ?_ ?_
      · rw [Set.disjoint_iff]; rintro _ ⟨hcz, ⟨y, hy, h⟩⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcz
        rcases hcz with rfl | rfl
        · exact y.2.ne h.symm
        · exact hy (Subtype.ext h)
      · rintro a hcz b ⟨y, hy, rfl⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcz
        rcases hcz with rfl | rfl
        · exact y.2
        · exact hUall (hz ▸ rfl) (by simpa [hz] using hy)
    · have hspM := ncard_edgeSet_eq_ncard_induce_add_of_all_cross (G := M) U hUall
      rw [hU, (by omega : Uᶜ.ncard = 2)] at hspM; omega
  · exact not_k23_of_join hN hB.ge (by omega) disjoint_compl_right (fun a ha b hb ↦ hall ha hb)

/-- **Outerplanar $P_4^{\mathrm{ind}}$-free edge bound (`main.tex:750-766`)**: every finite
outerplanar $P_4^{\mathrm{ind}}$-free graph on `1 ≤ Nat.card W` vertices has at most
`5 * (Nat.card W - 1) / 3` edges. -/
theorem outerplanar_pathFour_free_ncard_edgeSet_le {W : Type u} [Finite W] {H : SimpleGraph W}
    (hm1 : 1 ≤ Nat.card W) (hH : H.IsOuterplanar)
    (hfree : H.IsInducedSubgraphFree (pathGraph 4)) :
    H.edgeSet.ncard ≤ 5 * (Nat.card W - 1) / 3 := by
  classical
  suffices ∀ (m : ℕ) {U : Type u} [Finite U] {M : SimpleGraph U},
      Nat.card U = m → 1 ≤ m → M.IsOuterplanar →
      M.IsInducedSubgraphFree (pathGraph 4) → M.edgeSet.ncard ≤ 5 * (m - 1) / 3 from
    this (Nat.card W) rfl hm1 hH hfree
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro U _ M hm hm1' hM hMfree
    classical
    by_cases hm5 : m ≤ 5
    · interval_cases m
      · have hle := ncard_edgeSet_le_choose_two M; rw [hm] at hle
        have hc : Nat.choose 1 2 = 0 := by decide
        omega
      · have hle := ncard_edgeSet_le_choose_two M; rw [hm] at hle
        have hc : Nat.choose 2 2 = 1 := by decide
        omega
      · have hle := ncard_edgeSet_le_choose_two M; rw [hm] at hle
        have hc : Nat.choose 3 2 = 3 := by decide
        omega
      · have hle := hM.ncard_edgeSet_add_three_le (by omega); rw [hm] at hle; omega
      · simpa using outerplanar_five_cograph_le_six hm hM hMfree
    · have hm6 : 6 ≤ m := by omega
      let _ := Fintype.ofFinite U
      have : Nonempty U := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card U)).1
      have : Nontrivial U := by
        rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card]; omega
      by_cases hconn : M.Connected
      · have hco : M.IsCograph := (isCograph_iff_isInducedSubgraphFree M).mpr hMfree
        obtain ⟨B, hB1, hBle, hall⟩ := exists_symmetric_join_of_cograph hconn hco
        have hun : B.ncard + Bᶜ.ncard = m := by rw [Set.ncard_add_ncard_compl, hm]
        have hB_eq1 : B.ncard = 1 := by
          by_contra hne1
          exact not_k23_of_join hM (by omega) (by omega) disjoint_compl_right
            (fun a ha b hb ↦ hall ha hb)
        obtain ⟨v, hv⟩ := Set.ncard_eq_one.mp hB_eq1
        have hns : M.neighborSet v = ({v}ᶜ : Set U) := by
          ext w; exact ⟨fun h ↦ h.ne.symm, fun hw ↦ hall (hv ▸ rfl) (by simpa [hv] using hw)⟩
        let F := M.induce (M.neighborSet v)
        have hF_ac : F.IsAcyclic := hM.isAcyclic_induce_neighborSet v
        have hF_co : F.IsCograph := hco.induce _
        have hF_card : Nat.card ↥(M.neighborSet v) = m - 1 := by
          rw [Nat.card_coe_set_eq, hns, Set.ncard_compl, Set.ncard_singleton, hm]
        have hF_le : F.edgeSet.ncard ≤ 2 * (m - 1) / 3 := by
          refine ncard_edgeSet_le_two_mul_div_three_of_components (m - 1) hF_card fun x ↦ ?_
          let C := (F.connectedComponentMk x).supp
          change C.ncard ≤ 3 ∧ (F.induce C).edgeSet.ncard ≤ C.ncard - 1
          have hC_conn : (F.induce C).Connected := by
            rw [connected_iff]
            refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨x, rfl⟩⟩⟩
            obtain ⟨p⟩ := ConnectedComponent.exact (ha.trans hb.symm)
            have hp_stay : ∀ z ∈ p.support, z ∈ C := fun z hz ↦
              ConnectedComponent.sound (p.takeUntil z hz).reachable.symm |>.trans ha
            exact ⟨p.induce C hp_stay⟩
          have hC_ac : (F.induce C).IsAcyclic := fun _ p hp ↦
            hF_ac (p.map (Embedding.induce (G := F) C).toHom)
              (hp.map (Embedding.induce (G := F) C).injective)
          have hC_tree : (F.induce C).edgeSet.ncard + 1 = C.ncard := by
            have ht := (isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card (G := F.induce C)).mp
              ⟨hC_conn, hC_ac⟩
            rw [Nat.card_coe_set_eq] at ht; exact ht.2
          refine ⟨?_, by omega⟩
          by_contra hgt3
          have hC4 : 4 ≤ C.ncard := by omega
          let _ := Fintype.ofFinite ↥C
          have : Nonempty ↥C := ⟨⟨x, rfl⟩⟩
          have : Nontrivial ↥C := by
            rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card,
              Nat.card_coe_set_eq]; omega
          obtain ⟨D, hD1, hDle, hDall⟩ :=
            exists_symmetric_join_of_cograph hC_conn (hF_co.induce C)
          have hunD : D.ncard + Dᶜ.ncard = C.ncard := by
            rw [Set.ncard_add_ncard_compl, Nat.card_coe_set_eq]
          by_cases hD_eq1 : D.ncard = 1
          · obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hD_eq1
            have hA2 : ({v, z.1.1} : Set U).ncard = 2 := Set.ncard_pair z.1.2.ne
            let T : Set U := (fun y : ↥C ↦ y.1.1) '' Dᶜ
            have hT_ge3 : 3 ≤ T.ncard := by
              dsimp only [T]
              rw [Set.ncard_image_of_injective _ (fun a b h ↦ Subtype.ext (Subtype.ext h))]; omega
            refine not_k23_of_join hM hA2.ge hT_ge3 ?_ ?_
            · rw [Set.disjoint_iff]; rintro _ ⟨hvz, ⟨y, hy, h⟩⟩
              dsimp only at h
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hvz
              rcases hvz with rfl | rfl
              · exact y.1.2.ne h.symm
              · exact hy (hz ▸ Subtype.ext (Subtype.ext h))
            · rintro a hvz b ⟨y, hy, rfl⟩
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hvz
              rcases hvz with rfl | rfl
              · exact y.1.2
              · exact hDall (hz ▸ rfl) hy
          · have hD2 : 2 ≤ D.ncard := by omega
            have hDc2 : 2 ≤ Dᶜ.ncard := by omega
            have hspD := ncard_edgeSet_eq_ncard_induce_add_of_all_cross (G := F.induce C) D hDall
            have hprod : 2 * (C.ncard - 2) ≤ D.ncard * Dᶜ.ncard := by
              have hDc_eq : Dᶜ.ncard = C.ncard - D.ncard := by omega
              rw [hDc_eq]
              nlinarith
            omega
        have hsp := ncard_edgeSet_eq_ncard_induce_compl_add_ncard M v
        have hce : (M.induce ({v}ᶜ : Set U)).edgeSet.ncard = F.edgeSet.ncard := by
          dsimp [F]; rw [hns]
        have hns_card : (M.neighborSet v).ncard = m - 1 := by
          rw [hns, Set.ncard_compl, Set.ncard_singleton, hm]
        rw [hce, hns_card] at hsp
        omega
      · obtain ⟨A, hAne, hAcne, hno⟩ := exists_cut_of_not_connected hconn
        have hA1 : 1 ≤ A.ncard := hAne.ncard_pos; have hAc1 : 1 ≤ Aᶜ.ncard := hAcne.ncard_pos
        have hun : A.ncard + Aᶜ.ncard = m := by rw [Set.ncard_add_ncard_compl, hm]
        have hsp := ncard_edgeSet_eq_ncard_induce_add_of_no_cross (G := M) A hno
        have h1 := ih A.ncard (by omega) (Nat.card_coe_set_eq A) hA1 (hM.induce A)
          (hMfree.induce A)
        have h2 := ih Aᶜ.ncard (by omega) (Nat.card_coe_set_eq Aᶜ) hAc1 (hM.induce Aᶜ)
          (hMfree.induce Aᶜ)
        omega

end OuterplanarCographs

section PlanarUpperBound

universe v

private lemma spine_two_join_cograph_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) (hco : G.IsCograph) {A : Set V}
    (hA2 : A.ncard = 2) (hL5 : 5 ≤ Aᶜ.ncard)
    (hall : ∀ ⦃u v : V⦄, u ∈ A → v ∈ Aᶜ → G.Adj u v) :
    G.edgeSet.ncard ≤ 8 * (Nat.card V - 2) / 3 + 1 := by
  classical
  have hun : A.ncard + Aᶜ.ncard = Nat.card V := Set.ncard_add_ncard_compl A
  obtain ⟨u₀, u₁, hu01, hA_eq⟩ := Set.ncard_eq_two.mp hA2
  have hu₀A : u₀ ∈ A := by rw [hA_eq]; simp
  have hu₁A : u₁ ∈ A := by rw [hA_eq]; simp
  have hwp : G.IsWagnerPlanar := (isTopologicallyPlanar_iff_isWagnerPlanar G).mp hpl
  let F := G.induce Aᶜ
  have hF_co : F.IsCograph := hco.induce Aᶜ
  have hF_le : F.edgeSet.ncard ≤ 2 * Aᶜ.ncard / 3 := by
    refine ncard_edgeSet_le_two_mul_div_three_of_components Aᶜ.ncard (Nat.card_coe_set_eq Aᶜ)
      fun x ↦ ?_
    let C := (F.connectedComponentMk x).supp
    change C.ncard ≤ 3 ∧ (F.induce C).edgeSet.ncard ≤ C.ncard - 1
    have hC_conn : (F.induce C).Connected := by
      rw [connected_iff]
      refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨x, rfl⟩⟩⟩
      obtain ⟨p⟩ := ConnectedComponent.exact (ha.trans hb.symm)
      have hp_stay : ∀ z ∈ p.support, z ∈ C := fun z hz ↦
        ConnectedComponent.sound (p.takeUntil z hz).reachable.symm |>.trans ha
      exact ⟨p.induce C hp_stay⟩
    have hC_le3 : C.ncard ≤ 3 := by
      by_contra hgt3
      have hC4 : 4 ≤ C.ncard := by omega
      let _ := Fintype.ofFinite ↥C
      have : Nonempty ↥C := ⟨⟨x, rfl⟩⟩
      have : Nontrivial ↥C := by
        rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card,
          Nat.card_coe_set_eq]; omega
      obtain ⟨D, hD1, hDle, hDall⟩ :=
        exists_symmetric_join_of_cograph hC_conn (hF_co.induce C)
      have hunD : D.ncard + Dᶜ.ncard = C.ncard := by
        rw [Set.ncard_add_ncard_compl, Nat.card_coe_set_eq]
      by_cases hD_eq1 : D.ncard = 1
      · obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hD_eq1
        have hu₀z : u₀ ≠ z.1.1 := fun h ↦ z.1.2 (h ▸ hu₀A)
        have hu₁z : u₁ ≠ z.1.1 := fun h ↦ z.1.2 (h ▸ hu₁A)
        have hS3 : ({u₀, u₁, z.1.1} : Set V).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem (by simp [hu01, hu₀z]), Set.ncard_pair hu₁z]
        let T : Set V := (fun y : ↥C ↦ y.1.1) '' Dᶜ
        have hT_ge3 : 3 ≤ T.ncard := by
          dsimp only [T]
          rw [Set.ncard_image_of_injective _ (fun a b h ↦ Subtype.ext (Subtype.ext h))]; omega
        refine not_k33_of_join hpl hS3.ge hT_ge3 ?_ ?_
        · rw [Set.disjoint_iff]; rintro _ ⟨hs, ⟨y, hy, h⟩⟩
          dsimp only at h; subst h
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
          rcases hs with h | h | h
          · exact y.1.2 (h ▸ hu₀A)
          · exact y.1.2 (h ▸ hu₁A)
          · exact hy (hz ▸ Subtype.ext (Subtype.ext h))
        · rintro a hs b ⟨y, hy, rfl⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
          rcases hs with rfl | rfl | rfl
          · exact hall hu₀A y.1.2
          · exact hall hu₁A y.1.2
          · exact hDall (hz ▸ rfl) hy
      · by_cases hDc_ge3 : 3 ≤ Dᶜ.ncard
        · obtain ⟨S2, hS2_sub, hS2_card⟩ := Set.exists_subset_card_eq (show 2 ≤ D.ncard by omega)
          obtain ⟨d₁, d₂, hd12, hS2_eq⟩ := Set.ncard_eq_two.mp hS2_card
          have hd₁D : d₁ ∈ D := hS2_sub (hS2_eq ▸ by simp)
          have hd₂D : d₂ ∈ D := hS2_sub (hS2_eq ▸ by simp)
          have hu₀d₁ : u₀ ≠ d₁.1.1 := fun h ↦ d₁.1.2 (h ▸ hu₀A)
          have hu₀d₂ : u₀ ≠ d₂.1.1 := fun h ↦ d₂.1.2 (h ▸ hu₀A)
          have hd12v : d₁.1.1 ≠ d₂.1.1 := fun h ↦ hd12 (Subtype.ext (Subtype.ext h))
          have hS3 : ({u₀, d₁.1.1, d₂.1.1} : Set V).ncard = 3 := by
            rw [Set.ncard_insert_of_notMem (by simp [hu₀d₁, hu₀d₂]), Set.ncard_pair hd12v]
          let T : Set V := (fun y : ↥C ↦ y.1.1) '' Dᶜ
          have hT_ge3 : 3 ≤ T.ncard := by
            dsimp only [T]
            rw [Set.ncard_image_of_injective _ (fun a b h ↦ Subtype.ext (Subtype.ext h))]; omega
          refine not_k33_of_join hpl hS3.ge hT_ge3 ?_ ?_
          · rw [Set.disjoint_iff]; rintro _ ⟨hs, ⟨y, hy, h⟩⟩
            dsimp only at h; subst h
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
            rcases hs with h | h | h
            · exact y.1.2 (h ▸ hu₀A)
            · exact hy (Subtype.ext (Subtype.ext h) ▸ hd₁D)
            · exact hy (Subtype.ext (Subtype.ext h) ▸ hd₂D)
          · rintro a hs b ⟨y, hy, rfl⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
            rcases hs with rfl | rfl | rfl
            · exact hall hu₀A y.1.2
            · exact hDall hd₁D hy
            · exact hDall hd₂D hy
        · have hD_eq2 : D.ncard = 2 := by omega
          have hDc_eq2 : Dᶜ.ncard = 2 := by omega
          have hC_eq4 : C.ncard = 4 := by omega
          obtain ⟨d₁, d₂, hd12, hD_eq⟩ := Set.ncard_eq_two.mp hD_eq2
          obtain ⟨e₁, e₂, he12, hDc_eq⟩ := Set.ncard_eq_two.mp hDc_eq2
          have hd₁ : d₁ ∈ D := by rw [hD_eq]; simp
          have hd₂ : d₂ ∈ D := by rw [hD_eq]; simp
          have he₁ : e₁ ∈ Dᶜ := by rw [hDc_eq]; simp
          have he₂ : e₂ ∈ Dᶜ := by rw [hDc_eq]; simp
          have hex_z : (Cᶜ : Set ↥Aᶜ).Nonempty := by
            have hc_pos : 0 < (Cᶜ : Set ↥Aᶜ).ncard := by
              have hsumC : C.ncard + Cᶜ.ncard = Aᶜ.ncard := by
                rw [Set.ncard_add_ncard_compl, Nat.card_coe_set_eq]
              omega
            exact Set.nonempty_of_ncard_ne_zero (by omega)
          obtain ⟨z, hzC⟩ := hex_z
          let M : Fin 3 ⊕ Fin 3 → Set V
            | .inl 0 => {u₀, z.1}
            | .inl 1 => {d₁.1.1}
            | .inl 2 => {d₂.1.1}
            | .inr 0 => {u₁}
            | .inr 1 => {e₁.1.1}
            | .inr 2 => {e₂.1.1}
          apply hpl.not_isMinor_completeBipartiteGraph_fin3
          rw [isMinor_iff]
          refine ⟨M, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
          · rintro (i | j)
            · fin_cases i <;> simp [M]
            · fin_cases j <;> simp [M]
          · rintro (i | j)
            · fin_cases i
              · rw [connected_iff]
                refine ⟨?_, ⟨⟨u₀, by simp [M]⟩⟩⟩
                have huz : (G.induce (M (.inl 0))).Adj ⟨u₀, by simp [M]⟩ ⟨z.1, by simp [M]⟩ :=
                  hall hu₀A z.2
                rintro ⟨a, ha⟩ ⟨b, hb⟩
                simp only [M, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
                rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
                · exact Reachable.refl _
                · exact huz.reachable
                · exact huz.symm.reachable
                · exact Reachable.refl _
              · rw [connected_iff]; exact ⟨fun ⟨_, ha⟩ ⟨_, hb⟩ ↦ by simp_all [M], ⟨⟨_, rfl⟩⟩⟩
              · rw [connected_iff]; exact ⟨fun ⟨_, ha⟩ ⟨_, hb⟩ ↦ by simp_all [M], ⟨⟨_, rfl⟩⟩⟩
            · fin_cases j <;>
                (rw [connected_iff]; exact ⟨fun ⟨_, ha⟩ ⟨_, hb⟩ ↦ by simp_all [M], ⟨⟨_, rfl⟩⟩⟩)
          · have hdiff_DE : ∀ {a b : ↥C}, a ∈ D → b ∈ Dᶜ → a.1.1 ≠ b.1.1 := fun ha hb h ↦
              hb (Subtype.ext (Subtype.ext h) ▸ ha)
            have hdiff_z : ∀ y : ↥C, z.1 ≠ y.1.1 := fun y h ↦ hzC (Subtype.ext h ▸ y.2)
            rintro (i₁ | j₁) (i₂ | j₂) hne <;> rw [Set.disjoint_left]
            · fin_cases i₁ <;> fin_cases i₂ <;> dsimp only [M]
              · exact (hne rfl).elim
              · intro w hw1 hw2
                rw [Set.mem_singleton_iff] at hw2; subst hw2
                rcases Set.mem_insert_iff.mp hw1 with h | h
                · exact d₁.1.2 (h ▸ hu₀A)
                · exact hdiff_z d₁ (Set.mem_singleton_iff.mp h).symm
              · intro w hw1 hw2
                rw [Set.mem_singleton_iff] at hw2; subst hw2
                rcases Set.mem_insert_iff.mp hw1 with h | h
                · exact d₂.1.2 (h ▸ hu₀A)
                · exact hdiff_z d₂ (Set.mem_singleton_iff.mp h).symm
              · intro w hw1 hw2
                rw [Set.mem_singleton_iff] at hw1; subst hw1
                rcases Set.mem_insert_iff.mp hw2 with h | h
                · exact d₁.1.2 (h ▸ hu₀A)
                · exact hdiff_z d₁ (Set.mem_singleton_iff.mp h).symm
              · exact (hne rfl).elim
              · intro w hw1 hw2
                exact hd12 (Subtype.ext (Subtype.ext
                  ((Set.mem_singleton_iff.mp hw1).symm.trans (Set.mem_singleton_iff.mp hw2))))
              · intro w hw1 hw2
                rw [Set.mem_singleton_iff] at hw1; subst hw1
                rcases Set.mem_insert_iff.mp hw2 with h | h
                · exact d₂.1.2 (h ▸ hu₀A)
                · exact hdiff_z d₂ (Set.mem_singleton_iff.mp h).symm
              · intro w hw1 hw2
                exact hd12 (Subtype.ext (Subtype.ext
                  ((Set.mem_singleton_iff.mp hw2).symm.trans (Set.mem_singleton_iff.mp hw1))))
              · exact (hne rfl).elim
            · fin_cases i₁ <;> fin_cases j₂ <;> dsimp only [M]
              · intro w hw1 hw2
                rw [Set.mem_singleton_iff] at hw2; subst hw2
                rcases Set.mem_insert_iff.mp hw1 with h | h
                · exact hu01 h.symm
                · exact z.2 ((Set.mem_singleton_iff.mp h) ▸ hu₁A)
              · intro w hw1 hw2
                rw [Set.mem_singleton_iff] at hw2; subst hw2
                rcases Set.mem_insert_iff.mp hw1 with h | h
                · exact e₁.1.2 (h ▸ hu₀A)
                · exact hdiff_z e₁ (Set.mem_singleton_iff.mp h).symm
              · intro w hw1 hw2
                rw [Set.mem_singleton_iff] at hw2; subst hw2
                rcases Set.mem_insert_iff.mp hw1 with h | h
                · exact e₂.1.2 (h ▸ hu₀A)
                · exact hdiff_z e₂ (Set.mem_singleton_iff.mp h).symm
              · intro w hw1 hw2
                exact d₁.1.2
                  ((Set.mem_singleton_iff.mp hw1) ▸ (Set.mem_singleton_iff.mp hw2) ▸ hu₁A)
              · intro w hw1 hw2
                exact hdiff_DE hd₁ he₁
                  ((Set.mem_singleton_iff.mp hw1).symm.trans (Set.mem_singleton_iff.mp hw2))
              · intro w hw1 hw2
                exact hdiff_DE hd₁ he₂
                  ((Set.mem_singleton_iff.mp hw1).symm.trans (Set.mem_singleton_iff.mp hw2))
              · intro w hw1 hw2
                exact d₂.1.2
                  ((Set.mem_singleton_iff.mp hw1) ▸ (Set.mem_singleton_iff.mp hw2) ▸ hu₁A)
              · intro w hw1 hw2
                exact hdiff_DE hd₂ he₁
                  ((Set.mem_singleton_iff.mp hw1).symm.trans (Set.mem_singleton_iff.mp hw2))
              · intro w hw1 hw2
                exact hdiff_DE hd₂ he₂
                  ((Set.mem_singleton_iff.mp hw1).symm.trans (Set.mem_singleton_iff.mp hw2))
            · fin_cases j₁ <;> fin_cases i₂ <;> dsimp only [M]
              · intro w hw1 hw2
                rw [Set.mem_singleton_iff] at hw1; subst hw1
                rcases Set.mem_insert_iff.mp hw2 with h | h
                · exact hu01 h.symm
                · exact z.2 ((Set.mem_singleton_iff.mp h) ▸ hu₁A)
              · intro w hw1 hw2
                exact d₁.1.2
                  ((Set.mem_singleton_iff.mp hw2) ▸ (Set.mem_singleton_iff.mp hw1) ▸ hu₁A)
              · intro w hw1 hw2
                exact d₂.1.2
                  ((Set.mem_singleton_iff.mp hw2) ▸ (Set.mem_singleton_iff.mp hw1) ▸ hu₁A)
              · intro w hw1 hw2
                rw [Set.mem_singleton_iff] at hw1; subst hw1
                rcases Set.mem_insert_iff.mp hw2 with h | h
                · exact e₁.1.2 (h ▸ hu₀A)
                · exact hdiff_z e₁ (Set.mem_singleton_iff.mp h).symm
              · intro w hw1 hw2
                exact hdiff_DE hd₁ he₁
                  ((Set.mem_singleton_iff.mp hw2).symm.trans (Set.mem_singleton_iff.mp hw1))
              · intro w hw1 hw2
                exact hdiff_DE hd₂ he₁
                  ((Set.mem_singleton_iff.mp hw2).symm.trans (Set.mem_singleton_iff.mp hw1))
              · intro w hw1 hw2
                rw [Set.mem_singleton_iff] at hw1; subst hw1
                rcases Set.mem_insert_iff.mp hw2 with h | h
                · exact e₂.1.2 (h ▸ hu₀A)
                · exact hdiff_z e₂ (Set.mem_singleton_iff.mp h).symm
              · intro w hw1 hw2
                exact hdiff_DE hd₁ he₂
                  ((Set.mem_singleton_iff.mp hw2).symm.trans (Set.mem_singleton_iff.mp hw1))
              · intro w hw1 hw2
                exact hdiff_DE hd₂ he₂
                  ((Set.mem_singleton_iff.mp hw2).symm.trans (Set.mem_singleton_iff.mp hw1))
            · fin_cases j₁ <;> fin_cases j₂ <;> dsimp only [M]
              · exact (hne rfl).elim
              · intro w hw1 hw2
                exact e₁.1.2
                  ((Set.mem_singleton_iff.mp hw2) ▸ (Set.mem_singleton_iff.mp hw1) ▸ hu₁A)
              · intro w hw1 hw2
                exact e₂.1.2
                  ((Set.mem_singleton_iff.mp hw2) ▸ (Set.mem_singleton_iff.mp hw1) ▸ hu₁A)
              · intro w hw1 hw2
                exact e₁.1.2
                  ((Set.mem_singleton_iff.mp hw1) ▸ (Set.mem_singleton_iff.mp hw2) ▸ hu₁A)
              · exact (hne rfl).elim
              · intro w hw1 hw2
                exact he12 (Subtype.ext (Subtype.ext
                  ((Set.mem_singleton_iff.mp hw1).symm.trans (Set.mem_singleton_iff.mp hw2))))
              · intro w hw1 hw2
                exact e₂.1.2
                  ((Set.mem_singleton_iff.mp hw1) ▸ (Set.mem_singleton_iff.mp hw2) ▸ hu₁A)
              · intro w hw1 hw2
                exact he12 (Subtype.ext (Subtype.ext
                  ((Set.mem_singleton_iff.mp hw2).symm.trans (Set.mem_singleton_iff.mp hw1))))
              · exact (hne rfl).elim
          · rintro (i₁ | j₁) (i₂ | j₂) hadj
            · simp at hadj
            · fin_cases i₁ <;> fin_cases j₂ <;> dsimp only [M]
              · exact ⟨z.1, Or.inr rfl, u₁, rfl, (hall hu₁A z.2).symm⟩
              · exact ⟨u₀, Or.inl rfl, e₁.1.1, rfl, hall hu₀A e₁.1.2⟩
              · exact ⟨u₀, Or.inl rfl, e₂.1.1, rfl, hall hu₀A e₂.1.2⟩
              · exact ⟨d₁.1.1, rfl, u₁, rfl, (hall hu₁A d₁.1.2).symm⟩
              · exact ⟨d₁.1.1, rfl, e₁.1.1, rfl, hDall hd₁ he₁⟩
              · exact ⟨d₁.1.1, rfl, e₂.1.1, rfl, hDall hd₁ he₂⟩
              · exact ⟨d₂.1.1, rfl, u₁, rfl, (hall hu₁A d₂.1.2).symm⟩
              · exact ⟨d₂.1.1, rfl, e₁.1.1, rfl, hDall hd₂ he₁⟩
              · exact ⟨d₂.1.1, rfl, e₂.1.1, rfl, hDall hd₂ he₂⟩
            · fin_cases j₁ <;> fin_cases i₂ <;> dsimp only [M]
              · exact ⟨u₁, rfl, z.1, Or.inr rfl, hall hu₁A z.2⟩
              · exact ⟨u₁, rfl, d₁.1.1, rfl, hall hu₁A d₁.1.2⟩
              · exact ⟨u₁, rfl, d₂.1.1, rfl, hall hu₁A d₂.1.2⟩
              · exact ⟨e₁.1.1, rfl, u₀, Or.inl rfl, (hall hu₀A e₁.1.2).symm⟩
              · exact ⟨e₁.1.1, rfl, d₁.1.1, rfl, (hDall hd₁ he₁).symm⟩
              · exact ⟨e₁.1.1, rfl, d₂.1.1, rfl, (hDall hd₂ he₁).symm⟩
              · exact ⟨e₂.1.1, rfl, u₀, Or.inl rfl, (hall hu₀A e₂.1.2).symm⟩
              · exact ⟨e₂.1.1, rfl, d₁.1.1, rfl, (hDall hd₁ he₂).symm⟩
              · exact ⟨e₂.1.1, rfl, d₂.1.1, rfl, (hDall hd₂ he₂).symm⟩
            · simp at hadj
    refine ⟨hC_le3, ?_⟩
    have hCne : C.Nonempty := ⟨x, rfl⟩
    have hC_pos : 1 ≤ C.ncard := hCne.ncard_pos
    have hcases : C.ncard = 1 ∨ C.ncard = 2 ∨ C.ncard = 3 := by omega
    rcases hcases with hc | hc | hc
    · have hle := ncard_edgeSet_le_choose_two (F.induce C)
      rw [Nat.card_coe_set_eq, hc] at hle
      have hc1 : Nat.choose 1 2 = 0 := by decide
      omega
    · have hle := ncard_edgeSet_le_choose_two (F.induce C)
      rw [Nat.card_coe_set_eq, hc] at hle
      have hc2 : Nat.choose 2 2 = 1 := by decide
      omega
    · by_contra hgt2
      have hle3 := ncard_edgeSet_le_choose_two (F.induce C)
      rw [Nat.card_coe_set_eq, hc] at hle3
      have hch3 : Nat.choose 3 2 = 3 := by decide
      have hE3 : (F.induce C).edgeSet.ncard = 3 := by omega
      obtain ⟨c₀, c₁, c₂, h01, h02, h12, hC_eq⟩ := Set.ncard_eq_three.mp hc
      have hc₀ : c₀ ∈ C := by rw [hC_eq]; simp
      have hc₁ : c₁ ∈ C := by rw [hC_eq]; simp
      have hc₂ : c₂ ∈ C := by rw [hC_eq]; simp
      have htop_adj : ∀ a b : ↥C, a ≠ b → (F.induce C).Adj a b := by
        let _ := Fintype.ofFinite ↥C
        classical
        have hFcard : Fintype.card ↥C = 3 := by
          rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        have hsub : (F.induce C).edgeFinset ⊆ (⊤ : SimpleGraph ↥C).edgeFinset := fun e he ↦ by
          induction e using Sym2.ind with | _ p q =>
          rw [mem_edgeFinset, mem_edgeSet, top_adj]
          exact (F.induce C).ne_of_adj (by rwa [mem_edgeFinset, mem_edgeSet] at he)
        have htop_c : (⊤ : SimpleGraph ↥C).edgeFinset.card = 3 := by
          rw [card_edgeFinset_top_eq_card_choose_two, hFcard]; decide
        have heq_ef : (F.induce C).edgeFinset = (⊤ : SimpleGraph ↥C).edgeFinset :=
          Finset.eq_of_subset_of_card_le hsub (by
            rw [htop_c, ← Set.ncard_coe_finset, (F.induce C).coe_edgeFinset, hE3])
        intro a b hab
        have hmem_top : s(a, b) ∈ (⊤ : SimpleGraph ↥C).edgeFinset := by
          rw [mem_edgeFinset, mem_edgeSet, top_adj]
          exact hab
        have hmem_F : s(a, b) ∈ (F.induce C).edgeFinset := heq_ef.symm ▸ hmem_top
        rwa [mem_edgeFinset, mem_edgeSet] at hmem_F
      have hadj01 : G.Adj c₀.1 c₁.1 :=
        induce_adj.mp (induce_adj.mp (htop_adj ⟨c₀, hc₀⟩ ⟨c₁, hc₁⟩
          (fun h ↦ h01 (Subtype.ext_iff.mp h))))
      have hadj02 : G.Adj c₀.1 c₂.1 :=
        induce_adj.mp (induce_adj.mp (htop_adj ⟨c₀, hc₀⟩ ⟨c₂, hc₂⟩
          (fun h ↦ h02 (Subtype.ext_iff.mp h))))
      have hadj12 : G.Adj c₁.1 c₂.1 :=
        induce_adj.mp (induce_adj.mp (htop_adj ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
          (fun h ↦ h12 (Subtype.ext_iff.mp h))))
      have hex_z : (Cᶜ : Set ↥Aᶜ).Nonempty := by
        have hc_pos : 0 < (Cᶜ : Set ↥Aᶜ).ncard := by
          have hsumC : C.ncard + Cᶜ.ncard = Aᶜ.ncard := by
            rw [Set.ncard_add_ncard_compl, Nat.card_coe_set_eq]
          omega
        exact Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨z, hzC⟩ := hex_z
      let M5 : Fin 5 → Set V
        | 0 => {u₀, z.1}
        | 1 => {u₁}
        | 2 => {c₀.1}
        | 3 => {c₁.1}
        | 4 => {c₂.1}
      apply hwp.not_isMinor_completeGraph_fin5
      rw [isMinor_iff]
      refine ⟨M5, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
      · intro i; fin_cases i <;> simp [M5]
      · intro i
        fin_cases i
        · rw [connected_iff]
          refine ⟨?_, ⟨⟨u₀, by simp [M5]⟩⟩⟩
          have huz : (G.induce (M5 0)).Adj ⟨u₀, by simp [M5]⟩ ⟨z.1, by simp [M5]⟩ :=
            induce_adj.mpr (hall hu₀A z.2)
          rintro ⟨a, ha⟩ ⟨b, hb⟩
          simp only [M5, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact Reachable.refl _
          · exact huz.reachable
          · exact huz.symm.reachable
          · exact Reachable.refl _
        all_goals
          (rw [connected_iff]; exact ⟨fun ⟨_, ha⟩ ⟨_, hb⟩ ↦ by simp_all [M5], ⟨⟨_, rfl⟩⟩⟩)
      · intro i j hij; rw [Set.disjoint_left]
        have hzc : ∀ w ∈ C, z.1 ≠ w.1 := fun w hw h ↦ hzC (Subtype.ext h ▸ hw)
        fin_cases i <;> fin_cases j <;> dsimp only [M5]
        · exact (hij rfl).elim
        · intro w hw1 hw2
          rw [Set.mem_singleton_iff] at hw2; subst hw2
          rcases Set.mem_insert_iff.mp hw1 with h | h
          · exact hu01 h.symm
          · exact z.2 ((Set.mem_singleton_iff.mp h) ▸ hu₁A)
        · intro w hw1 hw2
          rw [Set.mem_singleton_iff] at hw2; subst hw2
          rcases Set.mem_insert_iff.mp hw1 with h | h
          · exact c₀.2 (h ▸ hu₀A)
          · exact hzc c₀ hc₀ (Set.mem_singleton_iff.mp h).symm
        · intro w hw1 hw2
          rw [Set.mem_singleton_iff] at hw2; subst hw2
          rcases Set.mem_insert_iff.mp hw1 with h | h
          · exact c₁.2 (h ▸ hu₀A)
          · exact hzc c₁ hc₁ (Set.mem_singleton_iff.mp h).symm
        · intro w hw1 hw2
          rw [Set.mem_singleton_iff] at hw2; subst hw2
          rcases Set.mem_insert_iff.mp hw1 with h | h
          · exact c₂.2 (h ▸ hu₀A)
          · exact hzc c₂ hc₂ (Set.mem_singleton_iff.mp h).symm
        · intro w hw1 hw2
          rw [Set.mem_singleton_iff] at hw1; subst hw1
          rcases Set.mem_insert_iff.mp hw2 with h | h
          · exact hu01 h.symm
          · exact z.2 ((Set.mem_singleton_iff.mp h) ▸ hu₁A)
        · exact (hij rfl).elim
        · intro w hw1 hw2
          exact c₀.2 ((Set.mem_singleton_iff.mp hw2) ▸ (Set.mem_singleton_iff.mp hw1) ▸ hu₁A)
        · intro w hw1 hw2
          exact c₁.2 ((Set.mem_singleton_iff.mp hw2) ▸ (Set.mem_singleton_iff.mp hw1) ▸ hu₁A)
        · intro w hw1 hw2
          exact c₂.2 ((Set.mem_singleton_iff.mp hw2) ▸ (Set.mem_singleton_iff.mp hw1) ▸ hu₁A)
        · intro w hw1 hw2
          rw [Set.mem_singleton_iff] at hw1; subst hw1
          rcases Set.mem_insert_iff.mp hw2 with h | h
          · exact c₀.2 (h ▸ hu₀A)
          · exact hzc c₀ hc₀ (Set.mem_singleton_iff.mp h).symm
        · intro w hw1 hw2
          exact c₀.2 ((Set.mem_singleton_iff.mp hw1) ▸ (Set.mem_singleton_iff.mp hw2) ▸ hu₁A)
        · exact (hij rfl).elim
        · intro w hw1 hw2
          exact h01 (Subtype.ext ((Set.mem_singleton_iff.mp hw1).symm.trans
            (Set.mem_singleton_iff.mp hw2)))
        · intro w hw1 hw2
          exact h02 (Subtype.ext ((Set.mem_singleton_iff.mp hw1).symm.trans
            (Set.mem_singleton_iff.mp hw2)))
        · intro w hw1 hw2
          rw [Set.mem_singleton_iff] at hw1; subst hw1
          rcases Set.mem_insert_iff.mp hw2 with h | h
          · exact c₁.2 (h ▸ hu₀A)
          · exact hzc c₁ hc₁ (Set.mem_singleton_iff.mp h).symm
        · intro w hw1 hw2
          exact c₁.2 ((Set.mem_singleton_iff.mp hw1) ▸ (Set.mem_singleton_iff.mp hw2) ▸ hu₁A)
        · intro w hw1 hw2
          exact h01 (Subtype.ext ((Set.mem_singleton_iff.mp hw2).symm.trans
            (Set.mem_singleton_iff.mp hw1)))
        · exact (hij rfl).elim
        · intro w hw1 hw2
          exact h12 (Subtype.ext ((Set.mem_singleton_iff.mp hw1).symm.trans
            (Set.mem_singleton_iff.mp hw2)))
        · intro w hw1 hw2
          rw [Set.mem_singleton_iff] at hw1; subst hw1
          rcases Set.mem_insert_iff.mp hw2 with h | h
          · exact c₂.2 (h ▸ hu₀A)
          · exact hzc c₂ hc₂ (Set.mem_singleton_iff.mp h).symm
        · intro w hw1 hw2
          exact c₂.2 ((Set.mem_singleton_iff.mp hw1) ▸ (Set.mem_singleton_iff.mp hw2) ▸ hu₁A)
        · intro w hw1 hw2
          exact h02 (Subtype.ext ((Set.mem_singleton_iff.mp hw2).symm.trans
            (Set.mem_singleton_iff.mp hw1)))
        · intro w hw1 hw2
          exact h12 (Subtype.ext ((Set.mem_singleton_iff.mp hw2).symm.trans
            (Set.mem_singleton_iff.mp hw1)))
        · exact (hij rfl).elim
      · intro i j hij
        fin_cases i <;> fin_cases j <;> dsimp only [M5]
        · exact (hij rfl).elim
        · exact ⟨z.1, Or.inr rfl, u₁, rfl, (hall hu₁A z.2).symm⟩
        · exact ⟨u₀, Or.inl rfl, c₀.1, rfl, hall hu₀A c₀.2⟩
        · exact ⟨u₀, Or.inl rfl, c₁.1, rfl, hall hu₀A c₁.2⟩
        · exact ⟨u₀, Or.inl rfl, c₂.1, rfl, hall hu₀A c₂.2⟩
        · exact ⟨u₁, rfl, z.1, Or.inr rfl, hall hu₁A z.2⟩
        · exact (hij rfl).elim
        · exact ⟨u₁, rfl, c₀.1, rfl, hall hu₁A c₀.2⟩
        · exact ⟨u₁, rfl, c₁.1, rfl, hall hu₁A c₁.2⟩
        · exact ⟨u₁, rfl, c₂.1, rfl, hall hu₁A c₂.2⟩
        · exact ⟨c₀.1, rfl, u₀, Or.inl rfl, (hall hu₀A c₀.2).symm⟩
        · exact ⟨c₀.1, rfl, u₁, rfl, (hall hu₁A c₀.2).symm⟩
        · exact (hij rfl).elim
        · exact ⟨c₀.1, rfl, c₁.1, rfl, hadj01⟩
        · exact ⟨c₀.1, rfl, c₂.1, rfl, hadj02⟩
        · exact ⟨c₁.1, rfl, u₀, Or.inl rfl, (hall hu₀A c₁.2).symm⟩
        · exact ⟨c₁.1, rfl, u₁, rfl, (hall hu₁A c₁.2).symm⟩
        · exact ⟨c₁.1, rfl, c₀.1, rfl, hadj01.symm⟩
        · exact (hij rfl).elim
        · exact ⟨c₁.1, rfl, c₂.1, rfl, hadj12⟩
        · exact ⟨c₂.1, rfl, u₀, Or.inl rfl, (hall hu₀A c₂.2).symm⟩
        · exact ⟨c₂.1, rfl, u₁, rfl, (hall hu₁A c₂.2).symm⟩
        · exact ⟨c₂.1, rfl, c₀.1, rfl, hadj02.symm⟩
        · exact ⟨c₂.1, rfl, c₁.1, rfl, hadj12.symm⟩
        · exact (hij rfl).elim
  have hsp := ncard_edgeSet_eq_ncard_induce_add_of_all_cross (G := G) A hall
  have hA_edge : (G.induce A).edgeSet.ncard ≤ 1 := by
    have hle := ncard_edgeSet_le_choose_two (G.induce A)
    rw [Nat.card_coe_set_eq, hA2] at hle; simpa [Nat.choose] using hle
  change G.edgeSet.ncard = (G.induce A).edgeSet.ncard + F.edgeSet.ncard + A.ncard * Aᶜ.ncard at hsp
  rw [hA2] at hsp hun
  omega

/-- **Upper bound on graphs (`Theorem \ref{P_4}`, `main.tex:308, 610-767`)**: every finite
topologically planar $P_4^{\mathrm{ind}}$-free graph on `7 ≤ Nat.card V` vertices has at most
`8 * (Nat.card V - 2) / 3 + 1` edges. -/
theorem ncard_edgeSet_pathFour_free_le {V : Type v} [Finite V] {G : SimpleGraph V}
    (hn : 7 ≤ Nat.card V) (hpl : G.IsTopologicallyPlanar)
    (hfree : G.IsInducedSubgraphFree (pathGraph 4)) :
    G.edgeSet.ncard ≤ 8 * (Nat.card V - 2) / 3 + 1 := by
  classical
  suffices ∀ (n : ℕ) {U : Type v} [Finite U] {H : SimpleGraph U},
      Nat.card U = n → 7 ≤ n → H.IsTopologicallyPlanar →
      H.IsInducedSubgraphFree (pathGraph 4) → H.edgeSet.ncard ≤ 8 * (n - 2) / 3 + 1 from
    this (Nat.card V) rfl hn hpl hfree
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U _ H hcard hn7 hHpl hHfree
    classical
    by_cases hn_eq7 : n = 7
    · subst hn_eq7
      exact ncard_edgeSet_pathFour_free_le_seven hcard hHpl hHfree
    · have hn8 : 8 ≤ n := by omega
      let _ := Fintype.ofFinite U
      have : Nonempty U := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card U)).1
      have : Nontrivial U := by
        rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card]; omega
      by_cases hconn : H.Connected
      · have hco : H.IsCograph := (isCograph_iff_isInducedSubgraphFree H).mpr hHfree
        obtain ⟨A, hA1, hAle, hall⟩ := exists_symmetric_join_of_cograph hconn hco
        have hun : A.ncard + Aᶜ.ncard = n := by rw [Set.ncard_add_ncard_compl, hcard]
        have hA2 : A.ncard ≤ 2 := by
          by_contra hgt2
          exact not_k33_of_join hHpl (by omega) (by omega) disjoint_compl_right
            (fun a ha b hb ↦ hall ha hb)
        rcases (by omega : A.ncard = 1 ∨ A.ncard = 2) with h1 | h2
        · obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp h1
          have hns : H.neighborSet u = ({u}ᶜ : Set U) := by
            ext w; exact ⟨fun h ↦ h.ne.symm, fun hw ↦ hall (hu ▸ rfl) (by simpa [hu] using hw)⟩
          have hsp := ncard_edgeSet_eq_ncard_induce_compl_add_ncard H u
          have hout : (H.induce ({u}ᶜ : Set U)).IsOuterplanar := by
            have := hHpl.isOuterplanar_induce_neighborSet u
            rwa [hns] at this
          have hle_out := outerplanar_pathFour_free_ncard_edgeSet_le
            (W := ↥({u}ᶜ : Set U))
            (by rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton, hcard]; omega)
            hout (hHfree.induce _)
          rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton, hcard] at hle_out
          rw [hns, Set.ncard_compl, Set.ncard_singleton, hcard] at hsp
          omega
        · rw [← hcard]
          exact spine_two_join_cograph_le hHpl hco h2 (by omega) hall
      · obtain ⟨A, hAne, hAcne, hno⟩ := exists_cut_of_not_connected hconn
        have hA1 : 1 ≤ A.ncard := hAne.ncard_pos; have hAc1 : 1 ≤ Aᶜ.ncard := hAcne.ncard_pos
        have hun : A.ncard + Aᶜ.ncard = n := by rw [Set.ncard_add_ncard_compl, hcard]
        have hsp := ncard_edgeSet_eq_ncard_induce_add_of_no_cross (G := H) A hno
        have hsub_bound : ∀ (S : Set U), 1 ≤ S.ncard → S.ncard < n →
            (H.induce S).edgeSet.ncard ≤
              if S.ncard ≤ 6 then (if S.ncard ≤ 2 then S.ncard - 1 else 3 * S.ncard - 6)
              else 8 * (S.ncard - 2) / 3 + 1 := by
          intro S hS1 hSlt
          split_ifs with hS6 hS2
          · have hle := ncard_edgeSet_le_choose_two (H.induce S)
            rw [Nat.card_coe_set_eq] at hle
            rcases (by omega : S.ncard = 1 ∨ S.ncard = 2) with hs | hs
            · rw [hs] at hle ⊢
              have hc1 : Nat.choose 1 2 = 0 := by decide
              omega
            · rw [hs] at hle ⊢
              have hc2 : Nat.choose 2 2 = 1 := by decide
              omega
          · exact ncard_edgeSet_induce_le_three_mul_sub_six hHpl (by omega)
          · exact ih S.ncard hSlt (Nat.card_coe_set_eq S) (by omega) (hHpl.induce S)
              (hHfree.induce S)
        have hA_b := hsub_bound A hA1 (by omega)
        have hAc_b := hsub_bound Aᶜ hAc1 (by omega)
        split_ifs at hA_b hAc_b <;> omega

/-- Exact value for `7 ≤ n` (`Theorem \ref{P_4}`, `main.tex:308`):
$\mathrm{ex}_{\mathcal{P}}(n, P_4^{\mathrm{ind}}) = \lfloor \frac{8}{3}(n - 2) \rfloor + 1$. -/
theorem inducedPlanarExtremalNumber_pathFour_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    inducedPlanarExtremalNumber n (pathGraph 4) = 8 * (n - 2) / 3 + 1 := by
  refine le_antisymm ?_ (le_inducedPlanarExtremalNumber_pathFour (by omega))
  rw [inducedPlanarExtremalNumber_le_iff]
  intro G hpl hfree
  simpa only [Nat.card_fin] using
    ncard_edgeSet_pathFour_free_le (by simpa only [Nat.card_fin] using hn) hpl hfree

/-- **Theorem 1.3 (`\label{P_4}`)** (`main.tex:303-310`): for every `3 ≤ n`,
$\mathrm{ex}_{\mathcal{P}}(n, P_4^{\mathrm{ind}}) = 3n - 6$ for `n ≤ 6` and
$\lfloor \frac{8}{3}(n - 2) \rfloor + 1$ for `n ≥ 7`. -/
theorem inducedPlanarExtremalNumber_pathFour {n : ℕ} (hn : 3 ≤ n) :
    inducedPlanarExtremalNumber n (pathGraph 4) =
      if n ≤ 6 then 3 * n - 6 else 8 * (n - 2) / 3 + 1 := by
  split_ifs with hn6
  · exact inducedPlanarExtremalNumber_pathFour_of_le_six hn hn6
  · exact inducedPlanarExtremalNumber_pathFour_of_seven_le (by omega)

end PlanarUpperBound

end Papers.arxiv_2604_25829
