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

import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski

/-!
# Common Neighbors of an Edge in $\Theta_4^{\mathrm{ind}}$-Free Planar Graphs

Formalizes `Lemma \ref{no_edge_has_3_com_nbhd}` from Section 2 of `arXiv:2604.25829`
(`main.tex:328-338`) under strictly standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`): in any $\Theta_4^{\mathrm{ind}}$-free planar graph,
the common neighbors of any edge form a clique of cardinality at most `2`, and any edge with `2`
common neighbors lies in a unique `4`-clique (which contains all common neighbors of any of its
edges).

## Main declarations

* `commonNeighbors_isClique_of_isInducedSubgraphFree_thetaFour`
* `ncard_commonNeighbors_le_two`
* `existsUnique_fourClique_of_ncard_commonNeighbors_eq_two`
* `commonNeighbors_subset_fourClique`
-/

public section

open SimpleGraph TauCeti

namespace Papers.arxiv_2604_25829

section CommonNeighbors

variable {V : Type*} {G : SimpleGraph V}

/-- In a $\Theta_4^{\mathrm{ind}}$-free graph, the common neighbors of any edge `G.Adj a b` form
a clique (`main.tex:328`). -/
theorem commonNeighbors_isClique_of_isInducedSubgraphFree_thetaFour
    (hfree : G.IsInducedSubgraphFree thetaFourGraph) {a b : V} (hab : G.Adj a b) :
    G.IsClique (G.commonNeighbors a b) := by
  intro x hx y hy hxy
  rw [mem_commonNeighbors] at hx hy
  exact isInducedSubgraphFree_thetaFourGraph_iff.mp hfree hab hxy hx.1 hx.2 hy.1 hy.2

private lemma exists_three_commonNeighbors_false
    (hpl : G.IsTopologicallyPlanar) (hfree : G.IsInducedSubgraphFree thetaFourGraph)
    {a b : V} (hab : G.Adj a b) {x y z : V}
    (hx : x ∈ G.commonNeighbors a b) (hy : y ∈ G.commonNeighbors a b)
    (hz : z ∈ G.commonNeighbors a b) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : False := by
  have hcl := commonNeighbors_isClique_of_isInducedSubgraphFree_thetaFour hfree hab
  rw [mem_commonNeighbors] at hx hy hz
  let f : Fin 5 → V
    | 0 => a
    | 1 => b
    | 2 => x
    | 3 => y
    | 4 => z
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [f] at hij
    all_goals first
      | rfl | exact (hab.ne hij).elim | exact (hx.1.ne hij).elim | exact (hy.1.ne hij).elim
      | exact (hz.1.ne hij).elim | exact (hab.ne hij.symm).elim | exact (hx.2.ne hij).elim
      | exact (hy.2.ne hij).elim | exact (hz.2.ne hij).elim | exact (hx.1.ne hij.symm).elim
      | exact (hx.2.ne hij.symm).elim | exact (hxy hij).elim | exact (hxz hij).elim
      | exact (hy.1.ne hij.symm).elim | exact (hy.2.ne hij.symm).elim
      | exact (hxy hij.symm).elim | exact (hyz hij).elim | exact (hz.1.ne hij.symm).elim
      | exact (hz.2.ne hij.symm).elim | exact (hxz hij.symm).elim | exact (hyz hij.symm).elim
  have hhom : ∀ {i j : Fin 5}, (completeGraph (Fin 5)).Adj i j → G.Adj (f i) (f j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [top_adj] at hij
    · exact (hij rfl).elim
    · exact hab
    · exact hx.1
    · exact hy.1
    · exact hz.1
    · exact hab.symm
    · exact (hij rfl).elim
    · exact hx.2
    · exact hy.2
    · exact hz.2
    · exact hx.1.symm
    · exact hx.2.symm
    · exact (hij rfl).elim
    · exact hcl hx hy hxy
    · exact hcl hx hz hxz
    · exact hy.1.symm
    · exact hy.2.symm
    · exact hcl hy hx hxy.symm
    · exact (hij rfl).elim
    · exact hcl hy hz hyz
    · exact hz.1.symm
    · exact hz.2.symm
    · exact hcl hz hx hxz.symm
    · exact hcl hz hy hyz.symm
    · exact (hij rfl).elim
  exact not_isTopologicallyPlanar_completeGraph_fin5
    (Copy.isTopologicallyPlanar ⟨⟨f, hhom⟩, hinj⟩ hpl)

private lemma commonNeighbors_finite
    (hpl : G.IsTopologicallyPlanar) (hfree : G.IsInducedSubgraphFree thetaFourGraph)
    {a b : V} (hab : G.Adj a b) : (G.commonNeighbors a b).Finite := by
  classical
  by_contra hinf
  obtain ⟨t, ht_sub, ht_card⟩ := Set.Infinite.exists_subset_card_eq hinf 3
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp ht_card
  exact exists_three_commonNeighbors_false hpl hfree hab
    (ht_sub (by simp)) (ht_sub (by simp)) (ht_sub (by simp)) hxy hxz hyz

/-- **Lemma 2.1 (`\label{no_edge_has_3_com_nbhd}`, part 1)**: in a $\Theta_4^{\mathrm{ind}}$-free
planar graph, every edge has at most `2` common neighbors. -/
theorem ncard_commonNeighbors_le_two
    (hpl : G.IsTopologicallyPlanar) (hfree : G.IsInducedSubgraphFree thetaFourGraph)
    {a b : V} (hab : G.Adj a b) : (G.commonNeighbors a b).ncard ≤ 2 := by
  classical
  by_contra hlt
  have h3 : 3 ≤ (G.commonNeighbors a b).ncard := by omega
  obtain ⟨t, ht_sub, ht_card⟩ := Set.exists_subset_card_eq h3
  have ht_fin : t.Finite := Set.finite_of_ncard_pos (by omega)
  obtain ⟨x, y, z, hxy, hxz, hyz, htf⟩ := Finset.card_eq_three.mp (by
    rw [← Set.ncard_coe_finset, ht_fin.coe_toFinset]; exact ht_card)
  have hx : x ∈ t := by rw [← ht_fin.mem_toFinset, htf]; simp
  have hy : y ∈ t := by rw [← ht_fin.mem_toFinset, htf]; simp
  have hz : z ∈ t := by rw [← ht_fin.mem_toFinset, htf]; simp
  exact exists_three_commonNeighbors_false hpl hfree hab
    (ht_sub hx) (ht_sub hy) (ht_sub hz) hxy hxz hyz

/-- **Lemma 2.1 (`\label{no_edge_has_3_com_nbhd}`, part 2)**: in a $\Theta_4^{\mathrm{ind}}$-free
planar graph, any edge with `2` common neighbors belongs to a unique `4`-clique. -/
theorem existsUnique_fourClique_of_ncard_commonNeighbors_eq_two
    (hpl : G.IsTopologicallyPlanar) (hfree : G.IsInducedSubgraphFree thetaFourGraph)
    {a b : V} (hab : G.Adj a b) (hcard : (G.commonNeighbors a b).ncard = 2) :
    ∃! S : Finset V, S.card = 4 ∧ a ∈ S ∧ b ∈ S ∧ G.IsClique (S : Set V) := by
  classical
  have hfin := commonNeighbors_finite hpl hfree hab
  have hfin_card : hfin.toFinset.card = 2 := by
    rw [← Set.ncard_coe_finset, hfin.coe_toFinset, hcard]
  obtain ⟨x, y, hxy, hxy_eq⟩ := Finset.card_eq_two.mp hfin_card
  have hx_mem : x ∈ G.commonNeighbors a b := by rw [← hfin.mem_toFinset, hxy_eq]; simp
  have hy_mem : y ∈ G.commonNeighbors a b := by rw [← hfin.mem_toFinset, hxy_eq]; simp
  have hx_cn : G.Adj a x ∧ G.Adj b x := (mem_commonNeighbors G).mp hx_mem
  have hy_cn : G.Adj a y ∧ G.Adj b y := (mem_commonNeighbors G).mp hy_mem
  have hcl := commonNeighbors_isClique_of_isInducedSubgraphFree_thetaFour hfree hab
  have hadj_xy : G.Adj x y := hcl hx_mem hy_mem hxy
  have hxa : x ≠ a := hx_cn.1.ne.symm
  have hxb : x ≠ b := hx_cn.2.ne.symm
  have hya : y ≠ a := hy_cn.1.ne.symm
  have hyb : y ≠ b := hy_cn.2.ne.symm
  refine ⟨{a, b, x, y}, ⟨?_, by simp, by simp, ?_⟩, ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [hab.ne, hxa.symm, hya.symm]),
      Finset.card_insert_of_notMem (by simp [hxb.symm, hyb.symm]),
      Finset.card_pair hxy]
  · intro u hu v hv huv
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
    · exact (huv rfl).elim
    · exact hab
    · exact hx_cn.1
    · exact hy_cn.1
    · exact hab.symm
    · exact (huv rfl).elim
    · exact hx_cn.2
    · exact hy_cn.2
    · exact hx_cn.1.symm
    · exact hx_cn.2.symm
    · exact (huv rfl).elim
    · exact hadj_xy
    · exact hy_cn.1.symm
    · exact hy_cn.2.symm
    · exact hadj_xy.symm
    · exact (huv rfl).elim
  · rintro S ⟨hScard, haS, hbS, hScl⟩
    have hsub : S \ {a, b} ⊆ {x, y} := by
      intro w hw
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hw
      push Not at hw
      have hwa : G.Adj a w := hScl haS hw.1 hw.2.1.symm
      have hwb : G.Adj b w := hScl hbS hw.1 hw.2.2.symm
      have hw_cn : w ∈ hfin.toFinset :=
        hfin.mem_toFinset.mpr ((mem_commonNeighbors G).mpr ⟨hwa, hwb⟩)
      rwa [hxy_eq] at hw_cn
    have hsub_eq : S \ {a, b} = {x, y} := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      have h2 : {a, b} ⊆ S := Finset.insert_subset haS (Finset.singleton_subset_iff.mpr hbS)
      have hdiff := Finset.card_sdiff_add_card_eq_card h2
      rw [Finset.card_pair hab.ne, hScard] at hdiff
      have hxy_card : ({x, y} : Finset V).card = 2 := Finset.card_pair hxy
      omega
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hwab : w = a ∨ w = b
    · rcases hwab with rfl | rfl
      · simp [haS]
      · simp [hbS]
    · push Not at hwab
      have hw_iff : w ∈ S ↔ w ∈ S \ {a, b} := by
        simp [Finset.mem_sdiff, hwab.1, hwab.2]
      rw [hw_iff, hsub_eq]
      simp [hwab.1, hwab.2]

/-- In a $\Theta_4^{\mathrm{ind}}$-free planar graph, any `4`-clique containing `u ≠ v` contains
every common neighbor of `u` and `v`. -/
theorem commonNeighbors_subset_fourClique
    (hpl : G.IsTopologicallyPlanar) (hfree : G.IsInducedSubgraphFree thetaFourGraph)
    {S : Finset V} (hScard : S.card = 4) (hScl : G.IsClique (S : Set V))
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) :
    G.commonNeighbors u v ⊆ (S : Set V) := by
  classical
  intro w hw
  by_contra hwS
  have hsub : (S \ {u, v}).card = 2 := by
    have h2 : {u, v} ⊆ S := Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)
    have hd := Finset.card_sdiff_add_card_eq_card h2
    rw [Finset.card_pair huv, hScard] at hd
    omega
  obtain ⟨y₁, y₂, hy₁₂, hy_eq⟩ := Finset.card_eq_two.mp hsub
  have hy₁_mem : y₁ ∈ S \ {u, v} := by rw [hy_eq]; simp
  have hy₂_mem : y₂ ∈ S \ {u, v} := by rw [hy_eq]; simp
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hy₁_mem hy₂_mem
  push Not at hy₁_mem hy₂_mem
  have hy₁_cn : y₁ ∈ G.commonNeighbors u v :=
    (mem_commonNeighbors G).mpr ⟨hScl hu hy₁_mem.1 hy₁_mem.2.1.symm,
      hScl hv hy₁_mem.1 hy₁_mem.2.2.symm⟩
  have hy₂_cn : y₂ ∈ G.commonNeighbors u v :=
    (mem_commonNeighbors G).mpr ⟨hScl hu hy₂_mem.1 hy₂_mem.2.1.symm,
      hScl hv hy₂_mem.1 hy₂_mem.2.2.symm⟩
  have hwy₁ : w ≠ y₁ := fun h ↦ hwS (h ▸ hy₁_mem.1)
  have hwy₂ : w ≠ y₂ := fun h ↦ hwS (h ▸ hy₂_mem.1)
  exact exists_three_commonNeighbors_false hpl hfree (hScl hu hv huv)
    hw hy₁_cn hy₂_cn hwy₁ hwy₂ hy₁₂

end CommonNeighbors

end Papers.arxiv_2604_25829
