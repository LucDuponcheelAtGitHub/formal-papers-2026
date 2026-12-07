module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Rosenke, Mark Scheibner,
   "Fanciful Figurines flip Free Flood-It -- Polynomial-Time Miniature Painting on Co-gem-free
   Graphs", arXiv:2602.00690 (v1), https://arxiv.org/abs/2602.00690. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00690.Defs

import Mathlib.Data.Nat.Find

/-!
# Structural Graph Observations for Cographs and Co-gem-free Graphs (`arXiv:2602.00690v1`)

This module proves Observations 1–4 of Section 2 (`sec:preliminaries`) of Rosenke and Scheibner
(`arXiv:2602.00690v1`), together with the dominating-edge corollary of Seinsche's theorem for
connected cographs used in Section 4 (`cor:painting_cographs`).

## Main results

* `obs_cograph_separator_pthree` (`obs:cograph_separator_pthree`): in a connected cograph `G`
  with separator `S`, every pair of vertices in distinct components of `G - S` has a common
  neighbor in `S`.
* `obs_cograph_separator_dominate` (`obs:cograph_separator_dominate`): every separator of a
  connected cograph `G` is a dominating set of `G`.
* `obs_cograph_separator_cover` (`obs:cograph_separator_cover`): any two disjoint separators of a
  connected cograph cover all vertices of `G`.
* `obs_cogemFree_dominatingPfour` (`obs:cogem-free_dominatingPfour`): every induced `P₄` in a
  co-gem-free graph is a dominating set.
* `connected_of_isCoGemFree_of_isInducedP4`: every co-gem-free graph containing an induced `P₄`
  is connected.
* `forall_exists_dominating_edge_of_isCograph`: in every finite nontrivial connected cograph,
  every vertex is incident to a dominating edge.
-/

public section

namespace Papers.arxiv_2602_00690

open SimpleGraph

variable {V : Type*}

/-- **Observation 1 (`obs:cograph_separator_pthree`)**: in a connected cograph `G`, any two
vertices `v, w ∉ S` lying in distinct connected components of `G - S` share a common neighbor
in `S`. -/
theorem obs_cograph_separator_pthree {G : SimpleGraph V} {S : Set V}
    (hconn : G.Connected) (hcog : G.IsCograph)
    {v w : V} (hv : v ∉ S) (hw : w ∉ S)
    (hdiff : ¬ (G.induce Sᶜ).Reachable ⟨v, hv⟩ ⟨w, hw⟩) :
    ∃ u ∈ S, G.Adj v u ∧ G.Adj u w := by
  classical
  have hex : ∃ n : ℕ, ∃ p : G.Walk v w, p.length = n := by
    obtain ⟨p⟩ := hconn.preconnected v w
    exact ⟨p.length, p, rfl⟩
  obtain ⟨p, hp_len⟩ := Nat.find_spec hex
  have hmin : ∀ q : G.Walk v w, Nat.find hex ≤ q.length := fun q ↦ Nat.find_min' hex ⟨q, rfl⟩
  match p with
  | .nil =>
    exact (hdiff Reachable.rfl).elim
  | .cons h₁ .nil =>
    exact (hdiff (Adj.reachable (show (G.induce Sᶜ).Adj ⟨v, hv⟩ ⟨w, hw⟩ from h₁))).elim
  | .cons (v := u) h₁ (.cons h₂ .nil) =>
    by_cases hu : u ∈ S
    · exact ⟨u, hu, h₁, h₂⟩
    · exfalso
      exact hdiff ((Adj.reachable (show (G.induce Sᶜ).Adj ⟨v, hv⟩ ⟨u, hu⟩ from h₁)).trans
        (Adj.reachable (show (G.induce Sᶜ).Adj ⟨u, hu⟩ ⟨w, hw⟩ from h₂)))
  | .cons (v := u₁) h₁ (.cons (v := u₂) h₂ (.cons (v := u₃) h₃ q)) =>
    exfalso
    have hp_n : q.length + 3 = Nat.find hex := by
      simpa [Walk.length_cons, Nat.add_assoc] using hp_len
    have h13 : ¬ G.Adj v u₂ := fun hadj ↦ by
      have hlt := hmin (.cons hadj (.cons h₃ q))
      simp only [Walk.length_cons] at hlt
      omega
    have h14 : ¬ G.Adj v u₃ := fun hadj ↦ by
      have hlt := hmin (.cons hadj q)
      simp only [Walk.length_cons] at hlt
      omega
    have h24 : ¬ G.Adj u₁ u₃ := fun hadj ↦ by
      have hlt := hmin (.cons h₁ (.cons hadj q))
      simp only [Walk.length_cons] at hlt
      omega
    exact (SimpleGraph.isCograph_iff_forall_four.mp hcog) v u₁ u₂ u₃
      ⟨h₁, h₂, h₃, h13, h14, h24⟩

/-- **Observation 2 (`obs:cograph_separator_dominate`)**: every separator `S` of a connected
cograph `G` is a dominating set of `G`. -/
theorem obs_cograph_separator_dominate {G : SimpleGraph V} {S : Set V}
    (hconn : G.Connected) (hcog : G.IsCograph) (hsep : IsSeparator G S) :
    G.IsDominatingSet S := by
  obtain ⟨a, b, ha, hb, hab⟩ := isSeparator_iff.mp hsep
  rw [SimpleGraph.isDominatingSet_iff]
  intro v
  by_cases hv : v ∈ S
  · exact Or.inl hv
  · right
    by_cases hva : (G.induce Sᶜ).Reachable ⟨v, hv⟩ ⟨a, ha⟩
    · have hvb : ¬ (G.induce Sᶜ).Reachable ⟨v, hv⟩ ⟨b, hb⟩ :=
        fun h ↦ hab (hva.symm.trans h)
      obtain ⟨u, huS, hvu, _⟩ := obs_cograph_separator_pthree hconn hcog hv hb hvb
      exact ⟨u, huS, hvu⟩
    · obtain ⟨u, huS, hvu, _⟩ := obs_cograph_separator_pthree hconn hcog hv ha hva
      exact ⟨u, huS, hvu⟩

/-- **Observation 3 (`obs:cograph_separator_cover`)**: if `S` and `T` are disjoint separators of
a connected cograph `G`, then `S ∪ T = Set.univ`. -/
theorem obs_cograph_separator_cover {G : SimpleGraph V} {S T : Set V}
    (hconn : G.Connected) (hcog : G.IsCograph)
    (hS : IsSeparator G S) (hT : IsSeparator G T) (hdisj : Disjoint S T) :
    S ∪ T = Set.univ := by
  ext x
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  by_contra hnot
  push Not at hnot
  obtain ⟨hxS, hxT⟩ := hnot
  obtain ⟨a₁, b₁, ha₁, hb₁, hab₁⟩ := isSeparator_iff.mp hS
  have hex_v : ∃ (v : V) (hv : v ∉ S), ¬ (G.induce Sᶜ).Reachable ⟨v, hv⟩ ⟨x, hxS⟩ := by
    by_cases hxa : (G.induce Sᶜ).Reachable ⟨a₁, ha₁⟩ ⟨x, hxS⟩
    · exact ⟨b₁, hb₁, fun hxb ↦ hab₁ (hxa.trans hxb.symm)⟩
    · exact ⟨a₁, ha₁, hxa⟩
  obtain ⟨v, hvS, hvx_nr⟩ := hex_v
  obtain ⟨a₂, b₂, ha₂, hb₂, hab₂⟩ := isSeparator_iff.mp hT
  have hex_z : ∃ (z : V) (hz : z ∉ T), ¬ (G.induce Tᶜ).Reachable ⟨x, hxT⟩ ⟨z, hz⟩ := by
    by_cases hxa : (G.induce Tᶜ).Reachable ⟨x, hxT⟩ ⟨a₂, ha₂⟩
    · exact ⟨b₂, hb₂, fun hxb ↦ hab₂ (hxa.symm.trans hxb)⟩
    · exact ⟨a₂, ha₂, hxa⟩
  obtain ⟨z, hzT, hxz_nr⟩ := hex_z
  obtain ⟨w, hwS, hvw, hwx⟩ := obs_cograph_separator_pthree hconn hcog hvS hxS hvx_nr
  obtain ⟨y, hyT, hxy, hyz⟩ := obs_cograph_separator_pthree hconn hcog hxT hzT hxz_nr
  have hwT : w ∉ T := Set.disjoint_left.mp hdisj hwS
  have hyS : y ∉ S := Set.disjoint_right.mp hdisj hyT
  have hnvx : ¬ G.Adj v x := fun h ↦ hvx_nr (Adj.reachable (show (G.induce Sᶜ).Adj ⟨v, hvS⟩
    ⟨x, hxS⟩ from h))
  have hnxz : ¬ G.Adj x z := fun h ↦ hxz_nr (Adj.reachable (show (G.induce Tᶜ).Adj ⟨x, hxT⟩
    ⟨z, hzT⟩ from h))
  have hnwz : ¬ G.Adj w z := fun h ↦ hxz_nr
    ((Adj.reachable (show (G.induce Tᶜ).Adj ⟨x, hxT⟩ ⟨w, hwT⟩ from hwx.symm)).trans
      (Adj.reachable (show (G.induce Tᶜ).Adj ⟨w, hwT⟩ ⟨z, hzT⟩ from h)))
  have hnvy : ¬ G.Adj v y := fun h ↦ hvx_nr
    ((Adj.reachable (show (G.induce Sᶜ).Adj ⟨v, hvS⟩ ⟨y, hyS⟩ from h)).trans
      (Adj.reachable (show (G.induce Sᶜ).Adj ⟨y, hyS⟩ ⟨x, hxS⟩ from hxy.symm)))
  have hP4 := SimpleGraph.isCograph_iff_forall_four.mp hcog
  by_cases hvz : G.Adj v z
  · exact hP4 x w v z ⟨hwx.symm, hvw.symm, hvz, fun h ↦ hnvx h.symm, hnxz, hnwz⟩
  · by_cases hwy : G.Adj w y
    · exact hP4 v w y z ⟨hvw, hwy, hyz, hnvy, hvz, hnwz⟩
    · exact hP4 v w x y ⟨hvw, hwx, hxy, hnvx, hnvy, hwy⟩

/-- **Observation 4 (`obs:cogem-free_dominatingPfour`)**: every induced `P₄` in a co-gem-free
graph `G` is a dominating set of `G`. -/
theorem obs_cogemFree_dominatingPfour {G : SimpleGraph V} {D : Set V}
    (hG : IsCoGemFree G) (hD : IsInducedP4 G D) : G.IsDominatingSet D := by
  obtain ⟨e⟩ := isInducedP4_iff.mp hD
  let a : V := (e 0).1
  let b : V := (e 1).1
  let c : V := (e 2).1
  let d : V := (e 3).1
  have haD : a ∈ D := (e 0).2
  have hbD : b ∈ D := (e 1).2
  have hcD : c ∈ D := (e 2).2
  have hdD : d ∈ D := (e 3).2
  have hab : G.Adj a b := e.map_rel_iff.mpr (by simp [pathGraph_adj])
  have hbc : G.Adj b c := e.map_rel_iff.mpr (by simp [pathGraph_adj])
  have hcd : G.Adj c d := e.map_rel_iff.mpr (by simp [pathGraph_adj])
  have hac : ¬ G.Adj a c := fun h ↦ by
    have := e.map_rel_iff.mp (show (G.induce D).Adj (e 0) (e 2) from h)
    simp [pathGraph_adj] at this
  have had : ¬ G.Adj a d := fun h ↦ by
    have := e.map_rel_iff.mp (show (G.induce D).Adj (e 0) (e 3) from h)
    simp [pathGraph_adj] at this
  have hbd : ¬ G.Adj b d := fun h ↦ by
    have := e.map_rel_iff.mp (show (G.induce D).Adj (e 1) (e 3) from h)
    simp [pathGraph_adj] at this
  rw [SimpleGraph.isDominatingSet_iff]
  intro x
  by_cases hxD : x ∈ D
  · exact Or.inl hxD
  · right
    by_contra hno
    push Not at hno
    exact (isCoGemFree_iff_forall_five.mp hG) a b c d x
      ⟨hab, hbc, hcd, hac, had, hbd,
        fun h ↦ hxD (h ▸ haD), fun h ↦ hxD (h ▸ hbD),
        fun h ↦ hxD (h ▸ hcD), fun h ↦ hxD (h ▸ hdD),
        fun h ↦ hno a haD h.symm, fun h ↦ hno b hbD h.symm,
        fun h ↦ hno c hcD h.symm, fun h ↦ hno d hdD h.symm⟩

/-- Every co-gem-free graph containing an induced `P₄` is connected. -/
theorem connected_of_isCoGemFree_of_isInducedP4 {G : SimpleGraph V} {D : Set V}
    (hG : IsCoGemFree G) (hD : IsInducedP4 G D) : G.Connected := by
  have hdom : G.IsDominatingSet D := obs_cogemFree_dominatingPfour hG hD
  have hDarea : IsPaintingArea G D := hD.isPaintingArea
  have huniv : IsPaintingArea G Set.univ :=
    isPaintingArea_of_superset_dominating hDarea hdom (Set.subset_univ D)
  obtain ⟨v₀, _⟩ := huniv.nonempty
  have : Nonempty V := ⟨v₀⟩
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨p⟩ := huniv.preconnected ⟨u, Set.mem_univ u⟩ ⟨v, Set.mem_univ v⟩
  exact ⟨p.map (Embedding.induce Set.univ).toHom⟩

/-- In a finite nontrivial connected cograph `G`, `V` admits a nontrivial complete-join partition
`A ⊔ Aᶜ`, so every vertex `u` is incident to a dominating edge `u v`. -/
theorem exists_join_partition_of_isCograph [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcog : G.IsCograph) :
    ∃ A : Set V, A.Nonempty ∧ Aᶜ.Nonempty ∧ ∀ ⦃u v : V⦄, u ∈ A → v ∉ A → G.Adj u v := by
  have hdiscC : ¬ Gᶜ.Preconnected := by
    rcases hcog.not_preconnected_or_not_preconnected_compl with h1 | h2
    · exact (h1 hconn.preconnected).elim
    · exact h2
  simp only [SimpleGraph.Preconnected, not_forall] at hdiscC
  obtain ⟨u₀, v₀, hnr⟩ := hdiscC
  refine ⟨{w | Gᶜ.Reachable u₀ w}, ⟨u₀, Reachable.rfl⟩, ⟨v₀, hnr⟩, fun u v hu hv ↦ ?_⟩
  by_contra hnadj
  have hne : u ≠ v := fun h ↦ hv (h ▸ hu)
  exact hv (hu.trans (Adj.reachable (show Gᶜ.Adj u v from ⟨hne, hnadj⟩)))

/-- In a finite nontrivial connected cograph `G`, every vertex `u` belongs to a dominating edge
`{u, v}` (`main.tex`, `cor:painting_cographs`). -/
theorem forall_exists_dominating_edge_of_isCograph [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcog : G.IsCograph) (u : V) :
    ∃ v : V, G.Adj u v ∧ G.IsDominatingSet ({u, v} : Set V) := by
  obtain ⟨A, ⟨a, ha⟩, ⟨b, hb⟩, hall⟩ := exists_join_partition_of_isCograph hconn hcog
  by_cases hu : u ∈ A
  · refine ⟨b, hall hu hb, SimpleGraph.isDominatingSet_iff.mpr fun x ↦ ?_⟩
    by_cases hx : x ∈ A
    · exact Or.inr ⟨b, by simp, hall hx hb⟩
    · exact Or.inr ⟨u, by simp, (hall hu hx).symm⟩
  · refine ⟨a, (hall ha hu).symm, SimpleGraph.isDominatingSet_iff.mpr fun x ↦ ?_⟩
    by_cases hx : x ∈ A
    · exact Or.inr ⟨u, by simp, hall hx hu⟩
    · exact Or.inr ⟨a, by simp, (hall ha hx).symm⟩

end Papers.arxiv_2602_00690
