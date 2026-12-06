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
public import Papers.arxiv_2604_25829.P5SeparatingTriangle

import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski

/-!
# Edge Amalgamations, 2-Cut Completions, and Petal Families

Provides reusable Wagner-planarity, edge-counting, and induced-path-freeness infrastructure for
graphs glued along a shared edge (`main.tex:1206-1208, 1215-1220, 1257`) under standard Lean
axioms (`[propext, Classical.choice, Quot.sound]`):
* `isTopologicallyPlanar_of_binary_edge_cover`: gluing two topologically planar graphs along a
  shared edge preserves topological planarity.
* `addCliqueOn_two_cut_isTopologicallyPlanar`: adding the edge between a separating 2-set `{x, y}`
  of a 2-connected topologically planar graph preserves topological planarity.
* `petalAmalgam` and `binaryPetalAmalgam`: finite families of petals glued along a shared spine
  edge `Fin 2`, together with `petalAmalgam_natCard`, `petalAmalgam_ncard_edgeSet`,
  `isTopologicallyPlanar_petalAmalgam`, and `isInducedSubgraphFree_pathGraph_petalAmalgam`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2604_25829

/-! ### 1. Binary Edge-Cover Planarity -/

section BinaryEdgeCover

variable {V : Type*}

private lemma adj_of_mem_pair {G : SimpleGraph V} {a b x y : V} (hab : G.Adj a b)
    (hx : x ∈ ({a, b} : Set V)) (hy : y ∈ ({a, b} : Set V)) (hne : x ≠ y) : G.Adj x y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hne rfl).elim
  · exact hab
  · exact hab.symm
  · exact (hne rfl).elim

private lemma exists_first_hit_edge_cover {G : SimpleGraph V} {a b : V} {S₁ S₂ : Set V}
    (hinter : S₁ ∩ S₂ = {a, b}) (hno_cross : ∀ ⦃x y : V⦄, x ∉ S₂ → y ∉ S₁ → ¬ G.Adj x y)
    {A : Set V} :
    ∀ {z y : A} (p : (G.induce A).Walk z y), z.1 ∉ S₁ → y.1 ∈ S₁ →
      ∃ (w : A) (_ : w.1 ∈ ({a, b} : Set V)) (q : (G.induce A).Walk w y), q.length < p.length
  | _, _, .nil, hz, hy => (hz hy).elim
  | _, _, .cons hzw q, hz, hy => by
    rename_i w
    have hzwG : G.Adj _ w.1 := induce_adj.mp hzw
    by_cases hw1 : w.1 ∈ S₁
    · have hw2 : w.1 ∈ S₂ := by by_contra hw2; exact hno_cross hw2 hz hzwG.symm
      exact ⟨w, hinter ▸ ⟨hw1, hw2⟩, q, Nat.lt_succ_self _⟩
    · obtain ⟨w', hw'ab, q', hlt⟩ := exists_first_hit_edge_cover hinter hno_cross q hw1 hy
      exact ⟨w', hw'ab, q', Nat.lt_succ_of_lt hlt⟩

private lemma reachable_inter_edge_cover {G : SimpleGraph V} {a b : V} (hab : G.Adj a b)
    {S₁ S₂ : Set V} (hinter : S₁ ∩ S₂ = {a, b})
    (hno_cross : ∀ ⦃x y : V⦄, x ∉ S₂ → y ∉ S₁ → ¬ G.Adj x y) {A : Set V} :
    ∀ (n : ℕ) {x y : A} (p : (G.induce A).Walk x y), p.length ≤ n →
      ∀ (hx : x.1 ∈ S₁) (hy : y.1 ∈ S₁),
      ((G.induce S₁).induce {u : ↥S₁ | u.1 ∈ A}).Reachable ⟨⟨x.1, hx⟩, x.2⟩ ⟨⟨y.1, hy⟩, y.2⟩
  | 0, _, _, p, hlen, _, _ => by
    obtain rfl := Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    exact Reachable.refl _
  | _ + 1, _, _, .nil, _, _, _ => Reachable.refl _
  | n + 1, x, y, .cons hxz q, hlen, hx, hy => by
    rename_i z
    have hxzG : G.Adj x.1 z.1 := induce_adj.mp hxz
    have hqlen : q.length ≤ n := Nat.le_of_succ_le_succ hlen
    by_cases hz : z.1 ∈ S₁
    · have hstep : ((G.induce S₁).induce {u : ↥S₁ | u.1 ∈ A}).Adj
          ⟨⟨x.1, hx⟩, x.2⟩ ⟨⟨z.1, hz⟩, z.2⟩ := induce_adj.mpr (induce_adj.mpr hxzG)
      exact hstep.reachable.trans
        (reachable_inter_edge_cover hab hinter hno_cross n q hqlen hz hy)
    · have hx2 : x.1 ∈ S₂ := by by_contra hx2; exact hno_cross hx2 hz hxzG
      have hxab : x.1 ∈ ({a, b} : Set V) := hinter ▸ ⟨hx, hx2⟩
      obtain ⟨w, hwab, q', hq'lt⟩ := exists_first_hit_edge_cover hinter hno_cross q hz hy
      have hw1 : w.1 ∈ S₁ := (hinter.symm ▸ hwab).1
      have hreach := reachable_inter_edge_cover hab hinter hno_cross n q'
        (hq'lt.le.trans hqlen) hw1 hy
      by_cases hxw : x.1 = w.1
      · have heq : (⟨⟨x.1, hx⟩, x.2⟩ : ↥{u : ↥S₁ | u.1 ∈ A}) = ⟨⟨w.1, hw1⟩, w.2⟩ :=
          Subtype.ext (Subtype.ext hxw)
        exact heq ▸ hreach
      · have hstep : ((G.induce S₁).induce {u : ↥S₁ | u.1 ∈ A}).Adj
            ⟨⟨x.1, hx⟩, x.2⟩ ⟨⟨w.1, hw1⟩, w.2⟩ :=
          induce_adj.mpr (induce_adj.mpr (adj_of_mem_pair hab hxab hwab hxw))
        exact hstep.reachable.trans hreach

private lemma minorModel_restrict_edge_cover {W : Type*} {G : SimpleGraph V} {a b : V}
    (hab : G.Adj a b) {S₁ S₂ : Set V} (hinter : S₁ ∩ S₂ = {a, b})
    (hno_cross : ∀ ⦃x y : V⦄, x ∉ S₂ → y ∉ S₁ → ¬ G.Adj x y)
    {H : SimpleGraph W} {B : W → Set V} (hB : IsMinorModel H G B)
    (hall : ∀ u : W, (B u ∩ S₁).Nonempty) :
    IsMinorModel H (G.induce S₁) (fun u ↦ {x : ↥S₁ | x.1 ∈ B u}) := by
  refine ⟨fun u ↦ let ⟨x, hxB, hx1⟩ := hall u; ⟨⟨x, hx1⟩, hxB⟩, fun u ↦ ?_,
    fun u v hne ↦ Set.disjoint_left.mpr fun x hxB hyB ↦
      Set.disjoint_left.mp (hB.disjoint hne) hxB hyB,
    fun {u v} hadjH ↦ ?_⟩
  · rw [connected_iff]
    obtain ⟨x₀, hx₀B, hx₀1⟩ := hall u
    refine ⟨fun ⟨⟨x, hx1⟩, hxB⟩ ⟨⟨y, hy1⟩, hyB⟩ ↦ ?_, ⟨⟨⟨x₀, hx₀1⟩, hx₀B⟩⟩⟩
    obtain ⟨p⟩ := (hB.connected u).preconnected ⟨x, hxB⟩ ⟨y, hyB⟩
    exact reachable_inter_edge_cover hab hinter hno_cross p.length p (le_refl _) hx1 hy1
  · obtain ⟨x, hxB, y, hyB, hadjG⟩ := hB.exists_adj hadjH
    have hex_ab : ∀ (w : W) {z : V}, z ∈ B w → z ∉ S₁ → ∃ z' ∈ B w, z' ∈ ({a, b} : Set V) :=
      fun w {z} hzB hz1 ↦ by
        obtain ⟨b₀, hb₀B, hb₀1⟩ := hall w
        obtain ⟨p⟩ := (hB.connected w).preconnected ⟨z, hzB⟩ ⟨b₀, hb₀B⟩
        obtain ⟨w', hw'ab, _⟩ := exists_first_hit_edge_cover hinter hno_cross p hz1 hb₀1
        exact ⟨w'.1, w'.2, hw'ab⟩
    have hdisj : ∀ {x' y'}, x' ∈ B u → y' ∈ B v → x' ≠ y' := fun hx' hy' heq ↦
      Set.disjoint_left.mp (hB.disjoint (H.ne_of_adj hadjH)) hx' (heq ▸ hy')
    by_cases hx1 : x ∈ S₁ <;> by_cases hy1 : y ∈ S₁
    · exact ⟨⟨x, hx1⟩, hxB, ⟨y, hy1⟩, hyB, induce_adj.mpr hadjG⟩
    · have hx2 : x ∈ S₂ := by by_contra hx2; exact hno_cross hx2 hy1 hadjG
      have hxab : x ∈ ({a, b} : Set V) := hinter ▸ ⟨hx1, hx2⟩
      obtain ⟨y', hy'B, hy'ab⟩ := hex_ab v hyB hy1
      exact ⟨⟨x, hx1⟩, hxB, ⟨y', (hinter.symm ▸ hy'ab).1⟩, hy'B,
        induce_adj.mpr (adj_of_mem_pair hab hxab hy'ab (hdisj hxB hy'B))⟩
    · have hy2 : y ∈ S₂ := by by_contra hy2; exact hno_cross hy2 hx1 hadjG.symm
      have hyab : y ∈ ({a, b} : Set V) := hinter ▸ ⟨hy1, hy2⟩
      obtain ⟨x', hx'B, hx'ab⟩ := hex_ab u hxB hx1
      exact ⟨⟨x', (hinter.symm ▸ hx'ab).1⟩, hx'B, ⟨y, hy1⟩, hyB,
        induce_adj.mpr (adj_of_mem_pair hab hx'ab hyab (hdisj hx'B hyB))⟩
    · obtain ⟨x', hx'B, hx'ab⟩ := hex_ab u hxB hx1
      obtain ⟨y', hy'B, hy'ab⟩ := hex_ab v hyB hy1
      exact ⟨⟨x', (hinter.symm ▸ hx'ab).1⟩, hx'B, ⟨y', (hinter.symm ▸ hy'ab).1⟩, hy'B,
        induce_adj.mpr (adj_of_mem_pair hab hx'ab hy'ab (hdisj hx'B hy'B))⟩

private lemma three_disjoint_meet_pair_false {W : Type*} {a b : V} (hab : a ≠ b)
    {B : W → Set V} (hdisj : Pairwise fun u v ↦ Disjoint (B u) (B v))
    (g : Fin 3 → W) (hginj : Function.Injective g)
    (hmeet : ∀ j : Fin 3, (B (g j) ∩ ({a, b} : Set V)).Nonempty) : False := by
  classical
  have hfin : ({a, b} : Set V).Finite := Set.toFinite _
  let _ : Fintype ↥({a, b} : Set V) := hfin.fintype
  let q : Fin 3 → ↥({a, b} : Set V) := fun j ↦
    ⟨(hmeet j).some, (hmeet j).some_mem.2⟩
  have hq_inj : Function.Injective q := fun i j hij ↦ by
    by_contra hne
    have heq : (hmeet i).some = (hmeet j).some := congrArg Subtype.val hij
    exact Set.disjoint_left.mp (hdisj (hginj.ne hne))
      (hmeet i).some_mem.1 (heq ▸ (hmeet j).some_mem.1)
  have hle := Fintype.card_le_of_injective q hq_inj
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
    Set.ncard_pair hab] at hle
  omega

/-- Gluing two topologically planar induced subgraphs `G.induce S₁` and `G.induce S₂` along a
shared edge `a - b` (`S₁ ∩ S₂ = {a, b}`, with no edges between `S₂ᶜ` and `S₁ᶜ`) preserves
topological planarity. -/
theorem isTopologicallyPlanar_of_binary_edge_cover [Finite V] {G : SimpleGraph V} {a b : V}
    (hab : G.Adj a b) {S₁ S₂ : Set V} (huniv : ∀ v : V, v ∈ S₁ ∨ v ∈ S₂)
    (hinter : S₁ ∩ S₂ = {a, b})
    (hno_cross : ∀ ⦃x y : V⦄, x ∉ S₂ → y ∉ S₁ → ¬ G.Adj x y)
    (hpl₁ : (G.induce S₁).IsTopologicallyPlanar)
    (hpl₂ : (G.induce S₂).IsTopologicallyPlanar) :
    G.IsTopologicallyPlanar := by
  rw [isTopologicallyPlanar_iff_isWagnerPlanar] at hpl₁ hpl₂ ⊢
  have hinter_symm : S₂ ∩ S₁ = {a, b} := Set.inter_comm S₂ S₁ ▸ hinter
  have hno_symm : ∀ ⦃x y : V⦄, x ∉ S₁ → y ∉ S₂ → ¬ G.Adj x y :=
    fun x y hx1 hy2 hxy ↦ hno_cross hy2 hx1 hxy.symm
  rw [isWagnerPlanar_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨B, hB⟩
    by_cases h1 : ∀ u, (B u ∩ S₁).Nonempty
    · exact hpl₁.not_isMinor_completeGraph_fin5
        ⟨_, minorModel_restrict_edge_cover hab hinter hno_cross hB h1⟩
    · by_cases h2 : ∀ u, (B u ∩ S₂).Nonempty
      · exact hpl₂.not_isMinor_completeGraph_fin5
          ⟨_, minorModel_restrict_edge_cover hab hinter_symm hno_symm hB h2⟩
      · push Not at h1 h2
        obtain ⟨u₀, hu₀⟩ := h1
        obtain ⟨v₀, hv₀⟩ := h2
        have hu₀_out : ∀ x ∈ B u₀, x ∉ S₁ := fun x hx hx1 ↦
          Set.eq_empty_iff_forall_notMem.mp hu₀ x ⟨hx, hx1⟩
        have hv₀_out : ∀ y ∈ B v₀, y ∉ S₂ := fun y hy hy2 ↦
          Set.eq_empty_iff_forall_notMem.mp hv₀ y ⟨hy, hy2⟩
        have hne : u₀ ≠ v₀ := fun heq ↦ by
          subst heq
          obtain ⟨x, hx⟩ := hB.nonempty u₀
          exact (huniv x).elim (hu₀_out x hx) (hv₀_out x hx)
        obtain ⟨x, hx, y, hy, hadj⟩ := hB.exists_adj hne
        exact hno_cross (hv₀_out y hy) (hu₀_out x hx) hadj.symm
  · rintro ⟨B, hB⟩
    by_cases h1 : ∀ u, (B u ∩ S₁).Nonempty
    · exact hpl₁.not_isMinor_completeBipartiteGraph_fin3
        ⟨_, minorModel_restrict_edge_cover hab hinter hno_cross hB h1⟩
    · by_cases h2 : ∀ u, (B u ∩ S₂).Nonempty
      · exact hpl₂.not_isMinor_completeBipartiteGraph_fin3
          ⟨_, minorModel_restrict_edge_cover hab hinter_symm hno_symm hB h2⟩
      · push Not at h1 h2
        obtain ⟨u₀, hu₀⟩ := h1
        obtain ⟨v₀, hv₀⟩ := h2
        have hu₀_out : ∀ x ∈ B u₀, x ∉ S₁ := fun x hx hx1 ↦
          Set.eq_empty_iff_forall_notMem.mp hu₀ x ⟨hx, hx1⟩
        have hv₀_out : ∀ y ∈ B v₀, y ∉ S₂ := fun y hy hy2 ↦
          Set.eq_empty_iff_forall_notMem.mp hv₀ y ⟨hy, hy2⟩
        have hnadj : ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u₀ v₀ := fun hadjH ↦ by
          obtain ⟨x, hx, y, hy, hadj⟩ := hB.exists_adj hadjH
          exact hno_cross (hv₀_out y hy) (hu₀_out x hx) hadj.symm
        have hmeet_ab : ∀ w : Fin 3 ⊕ Fin 3,
            (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u₀ w →
            (completeBipartiteGraph (Fin 3) (Fin 3)).Adj v₀ w →
            (B w ∩ ({a, b} : Set V)).Nonempty := fun w hw1 hw2 ↦ by
          obtain ⟨xu, hxu, z₂, hz₂B, hadj2⟩ := hB.exists_adj hw1
          obtain ⟨yv, hyv, z₁, hz₁B, hadj1⟩ := hB.exists_adj hw2
          have hz₂_S₂ : z₂ ∈ S₂ := by
            by_contra hz₂; exact hno_cross hz₂ (hu₀_out xu hxu) hadj2.symm
          have hz₁_S₁ : z₁ ∈ S₁ := by
            by_contra hz₁; exact hno_cross (hv₀_out yv hyv) hz₁ hadj1
          by_cases hz₂_S₁ : z₂ ∈ S₁
          · exact ⟨z₂, hz₂B, hinter ▸ ⟨hz₂_S₁, hz₂_S₂⟩⟩
          · obtain ⟨p⟩ := (hB.connected w).preconnected ⟨z₂, hz₂B⟩ ⟨z₁, hz₁B⟩
            obtain ⟨w', hw'ab, _⟩ := exists_first_hit_edge_cover hinter hno_cross p hz₂_S₁ hz₁_S₁
            exact ⟨w'.1, w'.2, hw'ab⟩
        rcases u₀ with i₀ | j₀ <;> rcases v₀ with i₁ | j₁
        · exact three_disjoint_meet_pair_false hab.ne (fun _ _ hne ↦ hB.disjoint hne)
            Sum.inr Sum.inr_injective fun j ↦ hmeet_ab (.inr j) (by simp) (by simp)
        · exact hnadj (by simp)
        · exact hnadj (by simp)
        · exact three_disjoint_meet_pair_false hab.ne (fun _ _ hne ↦ hB.disjoint hne)
            Sum.inl Sum.inl_injective fun i ↦ hmeet_ab (.inl i) (by simp) (by simp)

end BinaryEdgeCover

/-! ### 2. Planarity of Adding an Edge Across a 2-Cut -/

section TwoCutCompletion

variable {V : Type*}

private lemma walk_induce_to_insert {G : SimpleGraph V} {X : Set V} {x : V}
    {H : (G.induce Xᶜ).ConnectedComponent} :
    ∀ {a b : ↥Xᶜ}, (G.induce Xᶜ).Walk a b →
      (G.induce Xᶜ).connectedComponentMk b = H →
      (ha : a.1 ∈ insert x {v : V | ∃ hv : v ∈ Xᶜ,
        (G.induce Xᶜ).connectedComponentMk ⟨v, hv⟩ = H}) →
      (hb : b.1 ∈ insert x {v : V | ∃ hv : v ∈ Xᶜ,
        (G.induce Xᶜ).connectedComponentMk ⟨v, hv⟩ = H}) →
      (G.induce (insert x {v : V | ∃ hv : v ∈ Xᶜ,
        (G.induce Xᶜ).connectedComponentMk ⟨v, hv⟩ = H})).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩
  | _, _, .nil, _, _, _ => Reachable.refl _
  | a, b, .cons hab q, hbH, ha, hb => by
    rename_i c
    have hcH : (G.induce Xᶜ).connectedComponentMk c = H :=
      (ConnectedComponent.sound q.reachable).trans hbH
    have hc_mem : c.1 ∈ insert x {v : V | ∃ hv : v ∈ Xᶜ,
        (G.induce Xᶜ).connectedComponentMk ⟨v, hv⟩ = H} := Or.inr ⟨c.2, hcH⟩
    have hstep : (G.induce _).Adj ⟨a.1, ha⟩ ⟨c.1, hc_mem⟩ := induce_adj.mpr (induce_adj.mp hab)
    exact hstep.reachable.trans (walk_induce_to_insert q hbH hc_mem hb)

private lemma induce_addCliqueOn_two_isTopologicallyPlanar_of_other_comp [Finite V]
    {G : SimpleGraph V} (hpl : G.IsTopologicallyPlanar) (hconn : G.IsVertexConnected 2)
    {x y : V} (hxy : x ≠ y) (hnc : ¬ (G.induce ({x, y} : Set V)ᶜ).Connected)
    {S : Set V} (H : (G.induce ({x, y} : Set V)ᶜ).ConnectedComponent)
    (hdisjS : ∀ v ∈ S, ∀ hv : v ∈ ({x, y} : Set V)ᶜ,
      (G.induce ({x, y} : Set V)ᶜ).connectedComponentMk ⟨v, hv⟩ ≠ H) :
    ((addCliqueOn G {x, y}).induce S).IsTopologicallyPlanar := by
  classical
  rw [isTopologicallyPlanar_iff_isWagnerPlanar] at hpl ⊢
  let X : Set V := {x, y}
  have hX : X.ncard = 2 := Set.ncard_pair hxy
  let CH : Set V := {v : V | ∃ hv : v ∈ Xᶜ, (G.induce Xᶜ).connectedComponentMk ⟨v, hv⟩ = H}
  obtain ⟨wx, hwxH, hwx_adj⟩ :=
    obs1_cut_mem_exists_adj_component hconn (by decide) hX hnc H (by simp [X] : x ∈ X)
  obtain ⟨wy, hwyH, hwy_adj⟩ :=
    obs1_cut_mem_exists_adj_component hconn (by decide) hX hnc H (by simp [X] : y ∈ X)
  let B : ↥S → Set V := fun u ↦ if u.1 = x then insert x CH else {u.1}
  refine hpl.of_isMinor ⟨B, fun u ↦ ?_, fun u ↦ ?_, fun u v hne ↦ ?_, fun {u v} hadj ↦ ?_⟩
  · by_cases hux : u.1 = x
    · have hBu : B u = insert x CH := by simp only [B, hux, ↓reduceIte]
      rw [hBu]; exact ⟨x, Set.mem_insert x CH⟩
    · have hBu : B u = {u.1} := by simp only [B, hux, ↓reduceIte]
      rw [hBu]; exact ⟨u.1, rfl⟩
  · by_cases hux : u.1 = x
    · have hBu : B u = insert x CH := by simp only [B, hux, ↓reduceIte]
      rw [hBu, connected_iff]
      refine ⟨?_, ⟨⟨x, Set.mem_insert x CH⟩⟩⟩
      have hto_x : ∀ z : ↥(insert x CH),
          (G.induce (insert x CH)).Reachable z ⟨x, Set.mem_insert x CH⟩ := by
        rintro ⟨z, rfl | ⟨hzc, hzH⟩⟩
        · exact Reachable.refl _
        · obtain ⟨p⟩ := ConnectedComponent.exact (hzH.trans hwxH.symm)
          have hreach := walk_induce_to_insert (x := x) p hwxH
            (Or.inr ⟨hzc, hzH⟩) (Or.inr ⟨wx.2, hwxH⟩)
          have hstep : (G.induce (insert x CH)).Adj
              ⟨wx.1, Or.inr ⟨wx.2, hwxH⟩⟩ ⟨x, Set.mem_insert x CH⟩ :=
            induce_adj.mpr hwx_adj.symm
          exact hreach.trans hstep.reachable
      exact fun a b ↦ (hto_x a).trans (hto_x b).symm
    · have hBu : B u = {u.1} := by simp only [B, hux, ↓reduceIte]
      rw [hBu, connected_iff]
      refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨u.1, rfl⟩⟩⟩
      rw [Set.mem_singleton_iff] at ha hb
      subst ha; subst hb; exact Reachable.refl _
  · dsimp only [B]
    have huv : u.1 ≠ v.1 := Subtype.coe_ne_coe.mpr hne
    rw [Set.disjoint_left]
    intro z hzu hzv
    split_ifs at hzu hzv with hux hvx
    · exact huv (hux.trans hvx.symm)
    · rw [Set.mem_singleton_iff] at hzv; subst hzv
      rcases hzu with rfl | ⟨hvc, hvH⟩
      · exact hvx rfl
      · exact hdisjS v.1 v.2 hvc hvH
    · rw [Set.mem_singleton_iff] at hzu; subst hzu
      rcases hzv with rfl | ⟨huc, huH⟩
      · exact hux rfl
      · exact hdisjS u.1 u.2 huc huH
    · exact huv ((Set.mem_singleton_iff.mp hzu).symm.trans (Set.mem_singleton_iff.mp hzv))
  · have hmem_self : ∀ w : ↥S, w.1 ∈ B w := fun w ↦ by
      dsimp only [B]
      split_ifs with hwx
      · exact hwx ▸ Set.mem_insert x CH
      · exact rfl
    rcases addCliqueOn_adj.mp (induce_adj.mp hadj) with hG | ⟨huv_ne, huX, hvX⟩
    · exact ⟨u.1, hmem_self u, v.1, hmem_self v, hG⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at huX hvX
      rcases huX with hux | huy <;> rcases hvX with hvx | hvy
      · exact (huv_ne (hux.trans hvx.symm)).elim
      · have hBu : wy.1 ∈ B u := by simp only [B, hux, ↓reduceIte]; exact Or.inr ⟨wy.2, hwyH⟩
        have hBv : y ∈ B v := by simp only [B, hvy, hxy.symm, ↓reduceIte]; rfl
        exact ⟨wy.1, hBu, y, hBv, hwy_adj.symm⟩
      · have hBu : y ∈ B u := by simp only [B, huy, hxy.symm, ↓reduceIte]; rfl
        have hBv : wy.1 ∈ B v := by simp only [B, hvx, ↓reduceIte]; exact Or.inr ⟨wy.2, hwyH⟩
        exact ⟨y, hBu, wy.1, hBv, hwy_adj⟩
      · exact (huv_ne (huy.trans hvy.symm)).elim

/-- Adding the missing edge across a 2-vertex cut `{x, y}` of a finite 2-connected topologically
planar graph `G` preserves topological planarity (`main.tex:1215-1220`). -/
theorem addCliqueOn_two_cut_isTopologicallyPlanar [Finite V] {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) (hconn : G.IsVertexConnected 2) {x y : V} (hxy : x ≠ y)
    (hnc : ¬ (G.induce ({x, y} : Set V)ᶜ).Connected) :
    (addCliqueOn G {x, y}).IsTopologicallyPlanar := by
  classical
  let X : Set V := {x, y}
  have hX : X.ncard = 2 := Set.ncard_pair hxy
  have hcard3 : 3 ≤ Nat.card V := hconn.add_one_le_natCard
  have hXc_ne : (Xᶜ : Set V).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
    rw [hemp, Set.ncard_univ] at hX
    omega
  let u₀ : ↥Xᶜ := ⟨hXc_ne.some, hXc_ne.some_mem⟩
  have : Nonempty ↥Xᶜ := ⟨u₀⟩
  let H₁ : (G.induce Xᶜ).ConnectedComponent := (G.induce Xᶜ).connectedComponentMk u₀
  have hnp : ¬ (G.induce Xᶜ).Preconnected := fun hp ↦ hnc ⟨hp⟩
  simp only [Preconnected, not_forall] at hnp
  obtain ⟨a₀, b₀, hnr⟩ := hnp
  obtain ⟨H₂, hH₂⟩ : ∃ H₂ : (G.induce Xᶜ).ConnectedComponent, H₂ ≠ H₁ := by
    by_cases ha : (G.induce Xᶜ).connectedComponentMk a₀ = H₁
    · exact ⟨(G.induce Xᶜ).connectedComponentMk b₀,
        fun hb ↦ hnr (ConnectedComponent.exact (ha.trans hb.symm))⟩
    · exact ⟨(G.induce Xᶜ).connectedComponentMk a₀, ha⟩
  let A₁ : Set V := {v : V | ∃ hv : v ∈ Xᶜ, (G.induce Xᶜ).connectedComponentMk ⟨v, hv⟩ = H₁}
  let A₂ : Set V := Xᶜ \ A₁
  let S₁ : Set V := X ∪ A₁
  let S₂ : Set V := X ∪ A₂
  have hab' : (addCliqueOn G X).Adj x y :=
    addCliqueOn_adj.mpr (Or.inr ⟨hxy, by simp [X], by simp [X]⟩)
  have huniv : ∀ v : V, v ∈ S₁ ∨ v ∈ S₂ := fun v ↦ by
    by_cases hvX : v ∈ X
    · exact Or.inl (Or.inl hvX)
    · by_cases hvA : v ∈ A₁
      · exact Or.inl (Or.inr hvA)
      · exact Or.inr (Or.inr ⟨hvX, hvA⟩)
  have hinter : S₁ ∩ S₂ = {x, y} := by
    ext v
    simp only [S₁, S₂, A₂, Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff, X]
    constructor
    · rintro ⟨hv1 | hvA1, hv2 | ⟨_, hnvA1⟩⟩
      · exact hv1
      · exact hv1
      · exact hv2
      · exact (hnvA1 hvA1).elim
    · intro hv; exact ⟨Or.inl hv, Or.inl hv⟩
  have hno_cross : ∀ ⦃u v : V⦄, u ∉ S₂ → v ∉ S₁ → ¬ (addCliqueOn G X).Adj u v := by
    intro u v hu2 hv1 hadj
    have huA1 : u ∈ A₁ := (huniv u).resolve_right hu2 |>.resolve_left fun h ↦ hu2 (Or.inl h)
    have hvA2 : v ∈ A₂ := (huniv v).resolve_left hv1 |>.resolve_left fun h ↦ hv1 (Or.inl h)
    rcases addCliqueOn_adj.mp hadj with hG | ⟨_, huX, _⟩
    · obtain ⟨huc, huH⟩ := huA1
      have hadj' : (G.induce Xᶜ).Adj ⟨u, huc⟩ ⟨v, hvA2.1⟩ := induce_adj.mpr hG
      exact hvA2.2 ⟨hvA2.1, (ConnectedComponent.sound hadj'.reachable.symm).trans huH⟩
    · exact huA1.1 huX
  have hpl₁ : ((addCliqueOn G X).induce S₁).IsTopologicallyPlanar :=
    induce_addCliqueOn_two_isTopologicallyPlanar_of_other_comp hpl hconn hxy hnc H₂
      fun v hvS hvc hvH ↦ hvS.elim (fun hvX ↦ hvc hvX) fun ⟨_, hvH1⟩ ↦ hH₂ (hvH.symm.trans hvH1)
  have hpl₂ : ((addCliqueOn G X).induce S₂).IsTopologicallyPlanar :=
    induce_addCliqueOn_two_isTopologicallyPlanar_of_other_comp hpl hconn hxy hnc H₁
      fun v hvS hvc hvH ↦ hvS.elim (fun hvX ↦ hvc hvX) fun ⟨_, hnvA1⟩ ↦ hnvA1 ⟨hvc, hvH⟩
  exact isTopologicallyPlanar_of_binary_edge_cover hab' huniv hinter hno_cross hpl₁ hpl₂

end TwoCutCompletion

/-! ### 3. Indexed Petal Amalgamation Along `Fin 2` -/

section PetalAmalgam

/-- Indexed amalgamation of graphs `P i : SimpleGraph (Fin 2 ⊕ W i)` along the shared spine edge
`s(.inl 0, .inl 1)`. -/
@[expose] def petalAmalgam {ι : Type*} (W : ι → Type*)
    (P : ∀ i : ι, SimpleGraph (Fin 2 ⊕ W i)) :
    SimpleGraph (Fin 2 ⊕ Σ i : ι, W i) where
  Adj u v := match u, v with
    | .inl a, .inl b => a ≠ b
    | .inl a, .inr ⟨i, w⟩ => (P i).Adj (.inl a) (.inr w)
    | .inr ⟨i, w⟩, .inl b => (P i).Adj (.inr w) (.inl b)
    | .inr ⟨i, w₁⟩, .inr ⟨j, w₂⟩ => ∃ h : i = j, (P i).Adj (.inr w₁) (.inr (h ▸ w₂))
  symm := ⟨by
    rintro (a | ⟨i, w₁⟩) (b | ⟨j, w₂⟩) h
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · rcases h with ⟨rfl, hadj⟩; exact ⟨rfl, hadj.symm⟩⟩
  loopless := ⟨by
    rintro (a | ⟨i, w⟩) h
    · exact h rfl
    · rcases h with ⟨hii, hadj⟩
      have heq : hii = rfl := Subsingleton.elim hii rfl
      rw [heq] at hadj
      exact (P i).loopless.irrefl (.inr w) hadj⟩

/-- Binary amalgamation of two petals `P₁` and `P₂` along the shared spine edge `Fin 2`. -/
@[expose] def binaryPetalAmalgam {W₁ W₂ : Type*} (P₁ : SimpleGraph (Fin 2 ⊕ W₁))
    (P₂ : SimpleGraph (Fin 2 ⊕ W₂)) : SimpleGraph (Fin 2 ⊕ W₁ ⊕ W₂) where
  Adj u v := match u, v with
    | .inl a, .inl b => a ≠ b
    | .inl a, .inr (.inl w) => P₁.Adj (.inl a) (.inr w)
    | .inl a, .inr (.inr w) => P₂.Adj (.inl a) (.inr w)
    | .inr (.inl w), .inl b => P₁.Adj (.inr w) (.inl b)
    | .inr (.inr w), .inl b => P₂.Adj (.inr w) (.inl b)
    | .inr (.inl w₁), .inr (.inl w₂) => P₁.Adj (.inr w₁) (.inr w₂)
    | .inr (.inr w₁), .inr (.inr w₂) => P₂.Adj (.inr w₁) (.inr w₂)
    | .inr (.inl _), .inr (.inr _) => False
    | .inr (.inr _), .inr (.inl _) => False
  symm := ⟨by
    rintro (a | w₁ | w₁) (b | w₂ | w₂) h <;> first | exact h.symm | exact h.elim⟩
  loopless := ⟨by
    rintro (a | w | w) h
    · exact h rfl
    · exact P₁.loopless.irrefl (.inr w) h
    · exact P₂.loopless.irrefl (.inr w) h⟩

instance instDecidableRelBinaryPetalAmalgamAdj {W₁ W₂ : Type*}
    (P₁ : SimpleGraph (Fin 2 ⊕ W₁)) (P₂ : SimpleGraph (Fin 2 ⊕ W₂))
    [DecidableRel P₁.Adj] [DecidableRel P₂.Adj] :
    DecidableRel (binaryPetalAmalgam P₁ P₂).Adj := by
  rintro (a | w₁ | w₁) (b | w₂ | w₂) <;> dsimp [binaryPetalAmalgam] <;> infer_instance

@[simp] theorem binaryPetalAmalgam_adj_inl_inl {W₁ W₂ : Type*}
    (P₁ : SimpleGraph (Fin 2 ⊕ W₁)) (P₂ : SimpleGraph (Fin 2 ⊕ W₂)) (a b : Fin 2) :
    (binaryPetalAmalgam P₁ P₂).Adj (.inl a) (.inl b) ↔ a ≠ b := Iff.rfl

@[simp] theorem binaryPetalAmalgam_adj_inl_inr_inl {W₁ W₂ : Type*}
    (P₁ : SimpleGraph (Fin 2 ⊕ W₁)) (P₂ : SimpleGraph (Fin 2 ⊕ W₂)) (a : Fin 2) (w : W₁) :
    (binaryPetalAmalgam P₁ P₂).Adj (.inl a) (.inr (.inl w)) ↔ P₁.Adj (.inl a) (.inr w) := Iff.rfl

@[simp] theorem binaryPetalAmalgam_adj_inl_inr_inr {W₁ W₂ : Type*}
    (P₁ : SimpleGraph (Fin 2 ⊕ W₁)) (P₂ : SimpleGraph (Fin 2 ⊕ W₂)) (a : Fin 2) (w : W₂) :
    (binaryPetalAmalgam P₁ P₂).Adj (.inl a) (.inr (.inr w)) ↔ P₂.Adj (.inl a) (.inr w) := Iff.rfl

@[simp] theorem binaryPetalAmalgam_adj_inr_inl_inl {W₁ W₂ : Type*}
    (P₁ : SimpleGraph (Fin 2 ⊕ W₁)) (P₂ : SimpleGraph (Fin 2 ⊕ W₂)) (w : W₁) (b : Fin 2) :
    (binaryPetalAmalgam P₁ P₂).Adj (.inr (.inl w)) (.inl b) ↔ P₁.Adj (.inr w) (.inl b) := Iff.rfl

@[simp] theorem binaryPetalAmalgam_adj_inr_inr_inl {W₁ W₂ : Type*}
    (P₁ : SimpleGraph (Fin 2 ⊕ W₁)) (P₂ : SimpleGraph (Fin 2 ⊕ W₂)) (w : W₂) (b : Fin 2) :
    (binaryPetalAmalgam P₁ P₂).Adj (.inr (.inr w)) (.inl b) ↔ P₂.Adj (.inr w) (.inl b) := Iff.rfl

@[simp] theorem binaryPetalAmalgam_adj_inr_inl_inr_inl {W₁ W₂ : Type*}
    (P₁ : SimpleGraph (Fin 2 ⊕ W₁)) (P₂ : SimpleGraph (Fin 2 ⊕ W₂)) (w₁ w₂ : W₁) :
    (binaryPetalAmalgam P₁ P₂).Adj (.inr (.inl w₁)) (.inr (.inl w₂)) ↔
      P₁.Adj (.inr w₁) (.inr w₂) := Iff.rfl

@[simp] theorem binaryPetalAmalgam_adj_inr_inr_inr_inr {W₁ W₂ : Type*}
    (P₁ : SimpleGraph (Fin 2 ⊕ W₁)) (P₂ : SimpleGraph (Fin 2 ⊕ W₂)) (w₁ w₂ : W₂) :
    (binaryPetalAmalgam P₁ P₂).Adj (.inr (.inr w₁)) (.inr (.inr w₂)) ↔
      P₂.Adj (.inr w₁) (.inr w₂) := Iff.rfl

@[simp] theorem binaryPetalAmalgam_not_adj_inr_inl_inr_inr {W₁ W₂ : Type*}
    (P₁ : SimpleGraph (Fin 2 ⊕ W₁)) (P₂ : SimpleGraph (Fin 2 ⊕ W₂)) (w₁ : W₁) (w₂ : W₂) :
    ¬ (binaryPetalAmalgam P₁ P₂).Adj (.inr (.inl w₁)) (.inr (.inr w₂)) := id

@[simp] theorem binaryPetalAmalgam_not_adj_inr_inr_inr_inl {W₁ W₂ : Type*}
    (P₁ : SimpleGraph (Fin 2 ⊕ W₁)) (P₂ : SimpleGraph (Fin 2 ⊕ W₂)) (w₁ : W₂) (w₂ : W₁) :
    ¬ (binaryPetalAmalgam P₁ P₂).Adj (.inr (.inr w₁)) (.inr (.inl w₂)) := id

/-- Induced embedding of `binaryPetalAmalgam P₁ P₂` from spine-preserving induced embeddings
`P₁ ↪g M₁` and `P₂ ↪g M₂`. -/
def binaryPetalAmalgamMap {W₁ W₂ U₁ U₂ : Type*}
    {P₁ : SimpleGraph (Fin 2 ⊕ W₁)} {P₂ : SimpleGraph (Fin 2 ⊕ W₂)}
    {M₁ : SimpleGraph (Fin 2 ⊕ U₁)} {M₂ : SimpleGraph (Fin 2 ⊕ U₂)}
    (f₁ : W₁ ↪ U₁) (hf₁ : ∀ x y : Fin 2 ⊕ W₁,
      M₁.Adj (Sum.map id f₁ x) (Sum.map id f₁ y) ↔ P₁.Adj x y)
    (f₂ : W₂ ↪ U₂) (hf₂ : ∀ x y : Fin 2 ⊕ W₂,
      M₂.Adj (Sum.map id f₂ x) (Sum.map id f₂ y) ↔ P₂.Adj x y) :
    binaryPetalAmalgam P₁ P₂ ↪g binaryPetalAmalgam M₁ M₂ where
  toFun
    | .inl a => .inl a
    | .inr (.inl w) => .inr (.inl (f₁ w))
    | .inr (.inr w) => .inr (.inr (f₂ w))
  inj' := by
    rintro (a | w₁ | w₁) (b | w₂ | w₂) h <;> simp only [Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq] at h
    · exact congrArg Sum.inl h
    · exact congrArg (Sum.inr ∘ Sum.inl) (f₁.injective h)
    · exact congrArg (Sum.inr ∘ Sum.inr) (f₂.injective h)
  map_rel_iff' := by
    rintro (a | w₁ | w₁) (b | w₂ | w₂) <;> dsimp [binaryPetalAmalgam]
    · exact Iff.rfl
    · exact hf₁ (.inl a) (.inr w₂)
    · exact hf₂ (.inl a) (.inr w₂)
    · exact hf₁ (.inr w₁) (.inl b)
    · exact hf₁ (.inr w₁) (.inr w₂)
    · exact Iff.rfl
    · exact hf₂ (.inr w₁) (.inl b)
    · exact Iff.rfl
    · exact hf₂ (.inr w₁) (.inr w₂)

/-- Symmetry isomorphism `binaryPetalAmalgam P₁ P₂ ≃g binaryPetalAmalgam P₂ P₁`. -/
def binaryPetalAmalgamSymm {W₁ W₂ : Type*} (P₁ : SimpleGraph (Fin 2 ⊕ W₁))
    (P₂ : SimpleGraph (Fin 2 ⊕ W₂)) :
    binaryPetalAmalgam P₁ P₂ ≃g binaryPetalAmalgam P₂ P₁ where
  toFun
    | .inl a => .inl a
    | .inr (.inl w) => .inr (.inr w)
    | .inr (.inr w) => .inr (.inl w)
  invFun
    | .inl a => .inl a
    | .inr (.inl w) => .inr (.inr w)
    | .inr (.inr w) => .inr (.inl w)
  left_inv := by rintro (a | w | w) <;> rfl
  right_inv := by rintro (a | w | w) <;> rfl
  map_rel_iff' := by rintro (a | w₁ | w₁) (b | w₂ | w₂) <;> rfl

/-- Vertex count of `petalAmalgam W P`. -/
theorem petalAmalgam_natCard {ι : Type*} [Fintype ι] (W : ι → Type*) [∀ i, Fintype (W i)] :
    Nat.card (Fin 2 ⊕ Σ i : ι, W i) = 2 + ∑ i : ι, Fintype.card (W i) := by
  simp [Nat.card_eq_fintype_card]

private def singlePetalEmbedding {ι : Type*} {W : ι → Type*}
    (P : ∀ i : ι, SimpleGraph (Fin 2 ⊕ W i)) (i : ι)
    (hadj : (P i).Adj (.inl 0) (.inl 1)) :
    P i ↪g petalAmalgam W P where
  toFun
    | .inl a => .inl a
    | .inr w => .inr ⟨i, w⟩
  inj' := by
    rintro (a | w₁) (b | w₂) h <;> simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    · exact congrArg Sum.inl h
    · exact congrArg Sum.inr (Sigma.mk.inj_iff.mp h |>.2 |> eq_of_heq)
  map_rel_iff' := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    rintro (a | w₁) (b | w₂) <;> dsimp [petalAmalgam]
    · fin_cases a <;> fin_cases b
      · exact iff_of_false (not_not.mpr rfl) ((P i).loopless.irrefl _)
      · exact iff_of_true h01 hadj
      · exact iff_of_true h01.symm hadj.symm
      · exact iff_of_false (not_not.mpr rfl) ((P i).loopless.irrefl _)
    · exact Iff.rfl
    · exact Iff.rfl
    · exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨rfl, h⟩⟩

/-- Exact edge count of `petalAmalgam W P` when every petal contains the shared spine edge
`s(.inl 0, .inl 1)`. -/
theorem petalAmalgam_ncard_edgeSet {ι : Type*} [Fintype ι]
    (W : ι → Type*) [∀ i, Finite (W i)]
    (P : ∀ i : ι, SimpleGraph (Fin 2 ⊕ W i))
    (hspine : ∀ i : ι, (P i).Adj (.inl 0) (.inl 1)) :
    (petalAmalgam W P).edgeSet.ncard = 1 + ∑ i : ι, ((P i).edgeSet.ncard - 1) := by
  classical
  let _ : ∀ i, Fintype (W i) := fun i ↦ Fintype.ofFinite (W i)
  let G := petalAmalgam W P
  let e₀ : Sym2 (Fin 2 ⊕ Σ i : ι, W i) := s(.inl 0, .inl 1)
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have he₀ : e₀ ∈ G.edgeSet := by
    change s(.inl 0, .inl 1) ∈ G.edgeSet
    rw [mem_edgeSet]
    exact h01
  let emb (i : ι) : Sym2 (Fin 2 ⊕ W i) ↪ Sym2 (Fin 2 ⊕ Σ j : ι, W j) :=
    ⟨Sym2.map (singlePetalEmbedding P i (hspine i)),
      Sym2.map.injective (singlePetalEmbedding P i (hspine i)).injective⟩
  let Ei : ι → Finset (Sym2 (Fin 2 ⊕ Σ j : ι, W j)) := fun i ↦
    ((P i).edgeFinset.erase s(.inl 0, .inl 1)).map (emb i)
  have hpart : G.edgeFinset = insert e₀ (Finset.univ.biUnion Ei) := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Ei, Finset.mem_map, Finset.mem_erase, ne_eq]
    constructor
    · intro huv
      rcases u with a | ⟨i, w₁⟩ <;> rcases v with b | ⟨j, w₂⟩
      · fin_cases a <;> fin_cases b
        · exact (G.loopless.irrefl _ huv).elim
        · exact Or.inl rfl
        · exact Or.inl Sym2.eq_swap
        · exact (G.loopless.irrefl _ huv).elim
      · refine Or.inr ⟨j, s(.inl a, .inr w₂), ⟨?_, by rw [mem_edgeSet]; exact huv⟩, rfl⟩
        intro hs; rcases Sym2.eq_iff.mp hs with ⟨_, h⟩ | ⟨_, h⟩ <;> simp at h
      · refine Or.inr ⟨i, s(.inr w₁, .inl b), ⟨?_, by rw [mem_edgeSet]; exact huv⟩, rfl⟩
        intro hs; rcases Sym2.eq_iff.mp hs with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
      · rcases huv with ⟨rfl, hadj⟩
        refine Or.inr ⟨i, s(.inr w₁, .inr w₂), ⟨?_, by rw [mem_edgeSet]; exact hadj⟩, rfl⟩
        intro hs; rcases Sym2.eq_iff.mp hs with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
    · rintro (heq | ⟨i, e', ⟨_, he'P⟩, heq⟩)
      · have hmemG : s(u, v) ∈ G.edgeSet := heq ▸ he₀
        rwa [mem_edgeSet] at hmemG
      · induction e' using Sym2.ind with | _ x y =>
        rw [mem_edgeSet] at he'P
        have hadjG : G.Adj (singlePetalEmbedding P i (hspine i) x)
            (singlePetalEmbedding P i (hspine i) y) :=
          (singlePetalEmbedding P i (hspine i)).map_rel_iff.mpr he'P
        have hmemG : s(u, v) ∈ G.edgeSet := by
          rw [← heq]
          change Sym2.map (singlePetalEmbedding P i (hspine i)) s(x, y) ∈ G.edgeSet
          rw [Sym2.map_mk, mem_edgeSet]
          exact hadjG
        rwa [mem_edgeSet] at hmemG
  have he₀_notMem : e₀ ∉ Finset.univ.biUnion Ei := by
    intro hmem
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Ei, Finset.mem_map,
      Finset.mem_erase] at hmem
    rcases hmem with ⟨i, e', ⟨hne, _⟩, hmap⟩
    induction e' using Sym2.ind with | _ x y =>
    change Sym2.map (singlePetalEmbedding P i (hspine i)) s(x, y) = s(.inl 0, .inl 1) at hmap
    rw [Sym2.map_mk, Sym2.eq_iff] at hmap
    rcases x with a | wx <;> rcases y with b | wy
    · rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have ha : a = 0 := Sum.inl.inj h1
        have hb : b = 1 := Sum.inl.inj h2
        exact hne (by subst ha hb; rfl)
      · have ha : a = 1 := Sum.inl.inj h1
        have hb : b = 0 := Sum.inl.inj h2
        exact hne (by subst ha hb; exact Sym2.eq_swap)
    · rcases hmap with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
    · rcases hmap with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
    · rcases hmap with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset ι) Ei := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun e hi hj ↦ ?_
    simp only [Ei, Finset.mem_map, Finset.mem_erase] at hi hj
    rcases hi with ⟨e₁, ⟨hne₁, he₁P⟩, rfl⟩
    rcases hj with ⟨e₂, ⟨_, _⟩, heq⟩
    induction e₁ using Sym2.ind with | _ x₁ y₁ =>
    induction e₂ using Sym2.ind with | _ x₂ y₂ =>
    have hadj₁ : (P i).Adj x₁ y₁ := mem_edgeFinset.mp he₁P
    have hex_inr : (∃ w, x₁ = .inr w) ∨ (∃ w, y₁ = .inr w) := by
      rcases x₁ with a | wx <;> rcases y₁ with b | wy
      · exfalso
        fin_cases a <;> fin_cases b
        · exact (P i).loopless.irrefl _ hadj₁
        · exact hne₁ rfl
        · exact hne₁ Sym2.eq_swap
        · exact (P i).loopless.irrefl _ hadj₁
      · exact Or.inr ⟨wy, rfl⟩
      · exact Or.inl ⟨wx, rfl⟩
      · exact Or.inl ⟨wx, rfl⟩
    change Sym2.map (singlePetalEmbedding P j (hspine j)) s(x₂, y₂) =
      Sym2.map (singlePetalEmbedding P i (hspine i)) s(x₁, y₁) at heq
    rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at heq
    have hinr_eq : ∀ {w₁ : W i} {z : Fin 2 ⊕ W j},
        singlePetalEmbedding P j (hspine j) z = .inr ⟨i, w₁⟩ → False := by
      intro w₁ z hz
      rcases z with _ | w₂
      · cases hz
      · exact hij (Sigma.mk.inj_iff.mp (Sum.inr.inj hz)).1.symm
    rcases hex_inr with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rcases heq with ⟨h, _⟩ | ⟨_, h⟩ <;> exact hinr_eq h
    · rcases heq with ⟨_, h⟩ | ⟨h, _⟩ <;> exact hinr_eq h
  have hcard_Ei : ∀ i : ι, (Ei i).card = (P i).edgeSet.ncard - 1 := fun i ↦ by
    have hmem : s(.inl 0, .inl 1) ∈ (P i).edgeFinset := mem_edgeFinset.mpr (hspine i)
    rw [Finset.card_map, Finset.card_erase_of_mem hmem, ← (P i).coe_edgeFinset,
      Set.ncard_coe_finset]
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, hpart, Finset.card_insert_of_notMem he₀_notMem,
    Finset.card_biUnion hdisj]
  simp_rw [hcard_Ei]
  omega

/-- Topological planarity of `petalAmalgam W P` when every petal is topologically planar and
contains the shared spine edge `s(.inl 0, .inl 1)`. -/
theorem isTopologicallyPlanar_petalAmalgam {ι : Type*} [Finite ι]
    (W : ι → Type*) [∀ i, Finite (W i)]
    (P : ∀ i : ι, SimpleGraph (Fin 2 ⊕ W i))
    (hspine : ∀ i : ι, (P i).Adj (.inl 0) (.inl 1))
    (hpl : ∀ i : ι, (P i).IsTopologicallyPlanar) :
    (petalAmalgam W P).IsTopologicallyPlanar := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : ∀ i, Fintype (W i) := fun i ↦ Fintype.ofFinite (W i)
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  suffices ∀ s : Finset ι,
      (petalAmalgam (fun i : ↥s ↦ W i.1) (fun i : ↥s ↦ P i.1)).IsTopologicallyPlanar by
    let iso : petalAmalgam W P ≃g
        petalAmalgam (fun i : ↥(Finset.univ : Finset ι) ↦ W i.1) (fun i ↦ P i.1) :=
      { toFun := fun
          | .inl a => .inl a
          | .inr ⟨i, w⟩ => .inr ⟨⟨i, Finset.mem_univ i⟩, w⟩
        invFun := fun
          | .inl a => .inl a
          | .inr ⟨i, w⟩ => .inr ⟨i.1, w⟩
        left_inv := by rintro (a | ⟨i, w⟩) <;> rfl
        right_inv := by rintro (a | ⟨⟨i, _⟩, w⟩) <;> rfl
        map_rel_iff' := by
          rintro (a | ⟨i, w₁⟩) (b | ⟨j, w₂⟩) <;> dsimp [petalAmalgam]
          · exact Iff.rfl
          · exact Iff.rfl
          · exact Iff.rfl
          · refine ⟨fun ⟨h, ha⟩ ↦ ⟨congrArg Subtype.val h, ?_⟩,
              fun ⟨h, ha⟩ ↦ ⟨Subtype.ext h, ?_⟩⟩
            · cases h; exact ha
            · subst h; exact ha }
    exact iso.isTopologicallyPlanar_iff.mpr (this Finset.univ)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine isTopologicallyPlanar_of_card_le_four _ ?_
    have hc : Nat.card (Fin 2 ⊕ Σ i : ↥(∅ : Finset ι), W i.1) = 2 := by
      simp [Nat.card_eq_fintype_card]
    omega
  | @insert i₀ s hi₀ ih =>
    let G' := petalAmalgam (fun i : ↥(insert i₀ s) ↦ W i.1) (fun i ↦ P i.1)
    let S₁ : Set (Fin 2 ⊕ Σ i : ↥(insert i₀ s), W i.1) :=
      {v | match v with | .inl _ => True | .inr ⟨i, _⟩ => i.1 = i₀}
    let S₂ : Set (Fin 2 ⊕ Σ i : ↥(insert i₀ s), W i.1) :=
      {v | match v with | .inl _ => True | .inr ⟨i, _⟩ => i.1 ∈ s}
    have hab : G'.Adj (.inl 0) (.inl 1) := h01
    have huniv : ∀ v, v ∈ S₁ ∨ v ∈ S₂ := by
      rintro (a | ⟨⟨i, hi⟩, w⟩)
      · exact Or.inl trivial
      · rcases Finset.mem_insert.mp hi with rfl | his
        · exact Or.inl rfl
        · exact Or.inr his
    have hinter : S₁ ∩ S₂ = {.inl 0, .inl 1} := by
      ext v
      rcases v with a | ⟨⟨i, _⟩, w⟩
      · fin_cases a <;> simp [S₁, S₂]
      · simp only [S₁, S₂, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
          reduceCtorEq, or_self, iff_false, not_and]
        intro hii₀ his
        change i = i₀ at hii₀
        change i ∈ s at his
        exact hi₀ (hii₀ ▸ his)
    have hno_cross : ∀ ⦃x y⦄, x ∉ S₂ → y ∉ S₁ → ¬ G'.Adj x y := by
      rintro (a | ⟨⟨i, hi⟩, w₁⟩) (b | ⟨⟨j, hj⟩, w₂⟩) hx2 hy1 hadj
      · exact hx2 trivial
      · exact hx2 trivial
      · exact hy1 trivial
      · rcases hadj with ⟨heq, _⟩
        have hij : i = j := congrArg Subtype.val heq
        subst hij
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact hy1 rfl
        · exact hx2 his
    let iso₁ : P i₀ ≃g G'.induce S₁ :=
      { toFun := fun
          | .inl a => ⟨.inl a, trivial⟩
          | .inr w => ⟨.inr ⟨⟨i₀, Finset.mem_insert_self i₀ s⟩, w⟩, rfl⟩
        invFun := fun ⟨v, hv⟩ ↦ match v, hv with
          | .inl a, _ => .inl a
          | .inr ⟨⟨_, _⟩, w⟩, h => .inr (h ▸ w)
        left_inv := by rintro (a | w) <;> rfl
        right_inv := by
          rintro ⟨a | ⟨⟨i, hi⟩, w⟩, hv⟩
          · rfl
          · change i = i₀ at hv
            cases hv
            rfl
        map_rel_iff' := by
          rintro (a | w₁) (b | w₂)
          · rw [induce_adj]; dsimp [G', petalAmalgam]
            fin_cases a <;> fin_cases b
            · exact iff_of_false (not_not.mpr rfl) ((P i₀).loopless.irrefl _)
            · exact iff_of_true h01 (hspine i₀)
            · exact iff_of_true h01.symm (hspine i₀).symm
            · exact iff_of_false (not_not.mpr rfl) ((P i₀).loopless.irrefl _)
          · rw [induce_adj]; exact Iff.rfl
          · rw [induce_adj]; exact Iff.rfl
          · rw [induce_adj]; dsimp [G', petalAmalgam]
            exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨rfl, h⟩⟩ }
    let iso₂ : petalAmalgam (fun i : ↥s ↦ W i.1) (fun i ↦ P i.1) ≃g G'.induce S₂ :=
      { toFun := fun
          | .inl a => ⟨.inl a, trivial⟩
          | .inr ⟨⟨i, his⟩, w⟩ => ⟨.inr ⟨⟨i, Finset.mem_insert_of_mem his⟩, w⟩, his⟩
        invFun := fun ⟨v, hv⟩ ↦ match v, hv with
          | .inl a, _ => .inl a
          | .inr ⟨⟨i, _⟩, w⟩, his => .inr ⟨⟨i, his⟩, w⟩
        left_inv := by rintro (a | ⟨⟨i, _⟩, w⟩) <;> rfl
        right_inv := by rintro ⟨a | ⟨⟨i, _⟩, w⟩, _⟩ <;> rfl
        map_rel_iff' := by
          rintro (a | ⟨⟨i, his⟩, w₁⟩) (b | ⟨⟨j, hjs⟩, w₂⟩) <;>
            rw [induce_adj] <;> dsimp [G', petalAmalgam]
          · exact Iff.rfl
          · exact Iff.rfl
          · exact Iff.rfl
          · refine ⟨fun ⟨h, ha⟩ ↦ ?_, fun ⟨h, ha⟩ ↦ ?_⟩
            · have hij : i = j := congrArg Subtype.val h
              subst hij; exact ⟨rfl, ha⟩
            · have hij : i = j := congrArg Subtype.val h
              subst hij; exact ⟨rfl, ha⟩ }
    exact isTopologicallyPlanar_of_binary_edge_cover hab huniv hinter hno_cross
      (iso₁.symm.isTopologicallyPlanar_iff.mpr (hpl i₀))
      (iso₂.symm.isTopologicallyPlanar_iff.mpr ih)

private lemma exists_left_between_of_diff_petals {ι : Type*} {W : ι → Type*}
    {P : ∀ i : ι, SimpleGraph (Fin 2 ⊕ W i)} {k : ℕ}
    (f : pathGraph k ↪g petalAmalgam W P) :
    ∀ (d : ℕ) {x y : Fin k}, y.1 - x.1 ≤ d → x.1 < y.1 →
      ∀ {ix iy : ι} {wx : W ix} {wy : W iy},
      f x = .inr ⟨ix, wx⟩ → f y = .inr ⟨iy, wy⟩ → ix ≠ iy →
      ∃ (m : Fin k) (u : Fin 2), x.1 < m.1 ∧ m.1 < y.1 ∧ f m = .inl u
  | 0, _, _, hd, hxy, _, _, _, _, _, _, _ => by omega
  | d + 1, x, y, hd, hxy, ix, iy, wx, wy, hfx, hfy, hne => by
    have hy_lt := y.isLt
    let x' : Fin k := ⟨x.1 + 1, by omega⟩
    have hadj : (petalAmalgam W P).Adj (f x) (f x') :=
      f.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inl rfl))
    rcases hfx' : f x' with u | ⟨ix', wx'⟩
    · have hx'y : x'.1 < y.1 := by
        by_contra hge
        have hx'v : x'.1 = x.1 + 1 := rfl
        have heq : x' = y := Fin.ext (by omega)
        rw [heq, hfy] at hfx'
        cases hfx'
      exact ⟨x', u, Nat.lt_succ_self x.1, hx'y, hfx'⟩
    · rw [hfx, hfx'] at hadj
      rcases hadj with ⟨rfl, _⟩
      have hx'v : x'.1 = x.1 + 1 := rfl
      have hx'y : x'.1 < y.1 := by
        by_contra hge
        have heq : x' = y := Fin.ext (by omega)
        rw [heq, hfy] at hfx'
        exact hne (Sigma.mk.inj_iff.mp (Sum.inr.inj hfx')).1.symm
      obtain ⟨m, u, hm1, hm2, hfm⟩ := exists_left_between_of_diff_petals f d (by omega)
        hx'y hfx' hfy hne
      exact ⟨m, u, Nat.lt_trans (Nat.lt_succ_self x.1) hm1, hm2, hfm⟩

/-- Any `petalAmalgam W P` is $P_k^{\mathrm{ind}}$-free (`3 ≤ k`) whenever every single petal `P i`
and every binary amalgam `binaryPetalAmalgam (P i₁) (P i₂)` of distinct petals `i₁ ≠ i₂` is
$P_k^{\mathrm{ind}}$-free. -/
theorem isInducedSubgraphFree_pathGraph_petalAmalgam {ι : Type*}
    (W : ι → Type*) (P : ∀ i : ι, SimpleGraph (Fin 2 ⊕ W i))
    (hspine : ∀ i : ι, (P i).Adj (.inl 0) (.inl 1)) {k : ℕ} (hk : 3 ≤ k)
    (hsingle : ∀ i : ι, (P i).IsInducedSubgraphFree (pathGraph k))
    (hpair : ∀ i₁ i₂ : ι, i₁ ≠ i₂ →
      (binaryPetalAmalgam (P i₁) (P i₂)).IsInducedSubgraphFree (pathGraph k)) :
    (petalAmalgam W P).IsInducedSubgraphFree (pathGraph k) := by
  classical
  rintro ⟨f⟩
  let S : Finset ι := (Finset.univ : Finset (Fin k)).biUnion fun t ↦
    match f t with | .inl _ => ∅ | .inr ⟨i, _⟩ => {i}
  have hmem_S : ∀ {t : Fin k} {i : ι} {w : W i}, f t = .inr ⟨i, w⟩ → i ∈ S := fun {t i w} hft ↦ by
    refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, ?_⟩
    rw [hft]; exact Finset.mem_singleton_self i
  have hS_pos : 0 < S.card := by
    by_contra h0
    have hemp : S = ∅ := Finset.card_eq_zero.mp (by omega)
    have hall_left : ∀ t : Fin k, ∃ u : Fin 2, f t = .inl u := fun t ↦ by
      rcases hft : f t with u | ⟨i, w⟩
      · exact ⟨u, rfl⟩
      · exact False.elim (Finset.notMem_empty i (hemp ▸ hmem_S hft))
    choose g hg using hall_left
    have hginj : Function.Injective g := fun a b hab ↦
      f.injective (by rw [hg a, hg b, hab])
    have hle := Fintype.card_le_of_injective g hginj
    rw [Fintype.card_fin, Fintype.card_fin] at hle
    omega
  have hS_le2 : S.card ≤ 2 := by
    by_contra hgt
    obtain ⟨T, hTS, hT3⟩ := Finset.exists_subset_card_eq (show 3 ≤ S.card by omega)
    obtain ⟨i₀, i₁, i₂, h01, h02, h12, hTeq⟩ := Finset.card_eq_three.mp hT3
    have hex_t : ∀ i ∈ S, ∃ (t : Fin k) (w : W i), f t = .inr ⟨i, w⟩ := fun i hi ↦ by
      obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hi
      rcases hft : f t with u | ⟨j, w⟩
      · rw [hft] at ht; simp at ht
      · rw [hft, Finset.mem_singleton] at ht; subst ht; exact ⟨t, w, hft⟩
    obtain ⟨a₀, w₀, ha₀⟩ := hex_t i₀ (hTS (hTeq ▸ by simp))
    obtain ⟨a₁, w₁, ha₁⟩ := hex_t i₁ (hTS (hTeq ▸ by simp))
    obtain ⟨a₂, w₂, ha₂⟩ := hex_t i₂ (hTS (hTeq ▸ by simp))
    let U : Finset (Fin k) := {a₀, a₁, a₂}
    have ha01 : a₀ ≠ a₁ := fun h ↦
      h01 (Sigma.mk.inj_iff.mp (Sum.inr.inj (ha₀.symm.trans (h ▸ ha₁)))).1
    have ha02 : a₀ ≠ a₂ := fun h ↦
      h02 (Sigma.mk.inj_iff.mp (Sum.inr.inj (ha₀.symm.trans (h ▸ ha₂)))).1
    have ha12 : a₁ ≠ a₂ := fun h ↦
      h12 (Sigma.mk.inj_iff.mp (Sum.inr.inj (ha₁.symm.trans (h ▸ ha₂)))).1
    have hU3 : U.card = 3 := by
      dsimp [U]
      rw [Finset.card_insert_of_notMem (by simp [ha01, ha02]), Finset.card_pair ha12]
    let eU := U.orderIsoOfFin hU3
    let t₀ := (eU 0).1; let t₁ := (eU 1).1; let t₂ := (eU 2).1
    have ht01 : t₀.1 < t₁.1 := eU.strictMono (by decide : (0 : Fin 3) < 1)
    have ht12 : t₁.1 < t₂.1 := eU.strictMono (by decide : (1 : Fin 3) < 2)
    have hpet : ∀ r : Fin 3, ∃ (j : ι) (w : W j), f (eU r).1 = .inr ⟨j, w⟩ := fun r ↦ by
      have hm := (eU r).2
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact ⟨i₀, w₀, h ▸ ha₀⟩
      · exact ⟨i₁, w₁, h ▸ ha₁⟩
      · exact ⟨i₂, w₂, h ▸ ha₂⟩
    obtain ⟨j₀, v₀, hj₀⟩ := hpet 0
    obtain ⟨j₁, v₁, hj₁⟩ := hpet 1
    obtain ⟨j₂, v₂, hj₂⟩ := hpet 2
    have hpet_inj : ∀ r s : Fin 3, r ≠ s → ∀ {jr js : ι} {wr : W jr} {ws : W js},
        f (eU r).1 = .inr ⟨jr, wr⟩ → f (eU s).1 = .inr ⟨js, ws⟩ → jr ≠ js := by
      intro r s hrs jr js wr ws hr hs heq
      have hmem_r := (eU r).2; have hmem_s := (eU s).2
      have htr_ne : (eU r).1 ≠ (eU s).1 := fun h ↦ hrs (eU.injective (Subtype.ext h))
      have idx_eq : ∀ {x : Fin k} {i : ι} {wi : W i} {j : ι} {wj : W j},
          f x = .inr ⟨i, wi⟩ → f x = .inr ⟨j, wj⟩ → i = j := fun h1 h2 ↦
        (Sigma.mk.inj_iff.mp (Sum.inr.inj (h1.symm.trans h2))).1
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hmem_r hmem_s
      rcases hmem_r with h_r | h_r | h_r <;> rcases hmem_s with h_s | h_s | h_s
      · exact htr_ne (h_r.trans h_s.symm)
      · exact h01 ((idx_eq ha₀ (h_r ▸ hr)).trans (heq.trans (idx_eq (h_s ▸ hs) ha₁)))
      · exact h02 ((idx_eq ha₀ (h_r ▸ hr)).trans (heq.trans (idx_eq (h_s ▸ hs) ha₂)))
      · exact h01.symm ((idx_eq ha₁ (h_r ▸ hr)).trans (heq.trans (idx_eq (h_s ▸ hs) ha₀)))
      · exact htr_ne (h_r.trans h_s.symm)
      · exact h12 ((idx_eq ha₁ (h_r ▸ hr)).trans (heq.trans (idx_eq (h_s ▸ hs) ha₂)))
      · exact h02.symm ((idx_eq ha₂ (h_r ▸ hr)).trans (heq.trans (idx_eq (h_s ▸ hs) ha₀)))
      · exact h12.symm ((idx_eq ha₂ (h_r ▸ hr)).trans (heq.trans (idx_eq (h_s ▸ hs) ha₁)))
      · exact htr_ne (h_r.trans h_s.symm)
    obtain ⟨m₁, u₁, _, hm₁_lt, hfm₁⟩ := exists_left_between_of_diff_petals f (t₁.1 - t₀.1)
      (le_refl _) ht01 hj₀ hj₁ (hpet_inj 0 1 (by decide) hj₀ hj₁)
    obtain ⟨m₂, u₂, hm₂_gt, _, hfm₂⟩ := exists_left_between_of_diff_petals f (t₂.1 - t₁.1)
      (le_refl _) ht12 hj₁ hj₂ (hpet_inj 1 2 (by decide) hj₁ hj₂)
    have hm_ne : m₁ ≠ m₂ := fun h ↦ by have := congrArg Fin.val h; omega
    have hu_ne : u₁ ≠ u₂ := fun h ↦ hm_ne (f.injective (by rw [hfm₁, hfm₂, h]))
    have hadj_m : (pathGraph k).Adj m₁ m₂ :=
      f.map_rel_iff.mp (by rw [hfm₁, hfm₂]; exact hu_ne)
    rw [pathGraph_adj] at hadj_m
    omega
  rcases (by omega : S.card = 1 ∨ S.card = 2) with hS1 | hS2
  · obtain ⟨i₀, hi₀S⟩ := Finset.card_eq_one.mp hS1
    have hhit : ∀ t : Fin k, ∃ z : Fin 2 ⊕ W i₀,
        singlePetalEmbedding P i₀ (hspine i₀) z = f t := fun t ↦ by
      rcases hft : f t with u | ⟨i, w⟩
      · exact ⟨.inl u, rfl⟩
      · have hi : i = i₀ := Finset.mem_singleton.mp (hi₀S ▸ hmem_S hft)
        subst hi; exact ⟨.inr w, rfl⟩
    choose g hg using hhit
    refine hsingle i₀ ⟨⟨⟨g, fun a b hab ↦ f.injective (by rw [← hg a, ← hg b, hab])⟩,
      fun {a b} ↦ ?_⟩⟩
    change (P i₀).Adj (g a) (g b) ↔ (pathGraph k).Adj a b
    have hrel := (singlePetalEmbedding P i₀ (hspine i₀)).map_rel_iff (a := g a) (b := g b)
    rw [hg a, hg b] at hrel
    exact hrel.symm.trans (f.map_rel_iff (a := a) (b := b))
  · obtain ⟨i₁, i₂, hi12, hSeq⟩ := Finset.card_eq_two.mp hS2
    let emb12 : binaryPetalAmalgam (P i₁) (P i₂) ↪g petalAmalgam W P :=
      { toFun := fun
          | .inl u => .inl u
          | .inr (.inl w) => .inr ⟨i₁, w⟩
          | .inr (.inr w) => .inr ⟨i₂, w⟩
        inj' := by
          rintro (a | w₁ | w₁) (b | w₂ | w₂) h <;>
            simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
          · exact congrArg Sum.inl h
          · exact congrArg (Sum.inr ∘ Sum.inl) (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
          · exact (hi12 (Sigma.mk.inj_iff.mp h).1).elim
          · exact (hi12 (Sigma.mk.inj_iff.mp h).1.symm).elim
          · exact congrArg (Sum.inr ∘ Sum.inr) (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
        map_rel_iff' := by
          rintro (a | w₁ | w₁) (b | w₂ | w₂) <;> dsimp [binaryPetalAmalgam, petalAmalgam]
          · exact Iff.rfl
          · exact Iff.rfl
          · exact Iff.rfl
          · exact Iff.rfl
          · exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨rfl, h⟩⟩
          · exact ⟨fun ⟨h, _⟩ ↦ hi12 h, False.elim⟩
          · exact Iff.rfl
          · exact ⟨fun ⟨h, _⟩ ↦ hi12 h.symm, False.elim⟩
          · exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨rfl, h⟩⟩ }
    have hhit : ∀ t : Fin k, ∃ z : Fin 2 ⊕ W i₁ ⊕ W i₂, emb12 z = f t := fun t ↦ by
      rcases hft : f t with u | ⟨i, w⟩
      · exact ⟨.inl u, rfl⟩
      · have hi := hmem_S hft
        rw [hSeq, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact ⟨.inr (.inl w), rfl⟩
        · exact ⟨.inr (.inr w), rfl⟩
    choose g hg using hhit
    refine hpair i₁ i₂ hi12 ⟨⟨⟨g, fun a b hab ↦ f.injective (by rw [← hg a, ← hg b, hab])⟩,
      fun {a b} ↦ ?_⟩⟩
    change (binaryPetalAmalgam (P i₁) (P i₂)).Adj (g a) (g b) ↔ (pathGraph k).Adj a b
    have hrel := emb12.map_rel_iff (a := g a) (b := g b)
    rw [hg a, hg b] at hrel
    exact hrel.symm.trans (f.map_rel_iff (a := a) (b := b))

end PetalAmalgam

end Papers.arxiv_2604_25829
