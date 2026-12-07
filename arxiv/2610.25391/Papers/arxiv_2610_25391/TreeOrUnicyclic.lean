module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25391.GraphBalls
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import PaperLib.Combinatorics.SimpleGraph.CycleSpace

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Tree-or-Unicyclic Graphs, Induced Degree Bounds, and Path–Ball Intersections

Structural properties of connected graphs with at most `|V|` edges (`IsTreeOrUnicyclic`), bridging
to `SimpleGraph.IsUnicyclic` and `SimpleGraph.cyclomaticNumber`, induced degree-`≤ 2` existence,
shortest-path BFS spanning trees (`Connected.exists_isTree_le_dist_eq`), and `4r + 2` path–ball
intersection bounds for `arXiv:2610.25391v2`.

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

- `Papers.arxiv_2610_25391.IsTreeOrUnicyclic`,
  `Papers.arxiv_2610_25391.isTreeOrUnicyclic_iff_isTree_or_isUnicyclic`,
  `Papers.arxiv_2610_25391.isTreeOrUnicyclic_iff_connected_and_cyclomaticNumber_le_one`,
  `Papers.arxiv_2610_25391.IsTreeOrUnicyclic.cyclomaticNumber_le_one`.
- `Papers.arxiv_2610_25391.IsTreeOrUnicyclic.card_edgeFinset_induce_le`,
  `Papers.arxiv_2610_25391.IsTreeOrUnicyclic.induce_of_connected`,
  `Papers.arxiv_2610_25391.IsTreeOrUnicyclic.exists_vertex_degree_le_two`,
  `Papers.arxiv_2610_25391.exists_vertex_degree_le_two_of_forall_connected_induce`.
- `Papers.arxiv_2610_25391.Connected.exists_isTree_le_dist_eq`,
  `Papers.arxiv_2610_25391.IsTree.card_path_inter_closedBall_le`,
  `Papers.arxiv_2610_25391.IsTreeOrUnicyclic.card_path_inter_closedBall_le`.

## Source correspondence

`section/notation.tex` and
`section/rapid-mixing.tex` (`arXiv:2610.25391v2`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_25391

open SimpleGraph

/-! ### Tree-or-Unicyclic Graphs and Cyclomatic Rank -/

section TreeOrUnicyclicClass

variable {V : Type*}

private theorem isTree_iff_connected_and_card_edgeFinset_add_one [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.IsTree ↔ G.Connected ∧ G.edgeFinset.card + 1 = Fintype.card V := by
  rw [G.isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    G.edgeFinset_card]

private theorem connected_card_le_card_edgeFinset_add_one [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) : Fintype.card V ≤ G.edgeFinset.card + 1 := by
  have h := hG.card_vert_le_card_edgeSet_add_one
  rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← G.edgeFinset_card] at h

/-- A finite simple graph is *tree-or-unicyclic* if it is connected and has at most as many
edges as vertices. -/
def IsTreeOrUnicyclic [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.Connected ∧ G.edgeFinset.card ≤ Fintype.card V

theorem isTreeOrUnicyclic_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsTreeOrUnicyclic G = (G.Connected ∧ G.edgeFinset.card ≤ Fintype.card V) := rfl

theorem isTreeOrUnicyclic_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsTreeOrUnicyclic G ↔ G.Connected ∧ G.edgeFinset.card ≤ Fintype.card V := Iff.rfl

/-- A finite graph is tree-or-unicyclic iff it is either a tree or unicyclic. -/
theorem isTreeOrUnicyclic_iff_isTree_or_isUnicyclic [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsTreeOrUnicyclic G ↔ G.IsTree ∨ G.IsUnicyclic := by
  rw [isTreeOrUnicyclic_iff, isTree_iff_connected_and_card_edgeFinset_add_one,
    SimpleGraph.isUnicyclic_iff]
  refine ⟨fun ⟨hconn, hle⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨hc, h⟩ ↦ ⟨hc, by omega⟩)
    (fun ⟨hc, h⟩ ↦ ⟨hc, h.le⟩)⟩
  have hge := connected_card_le_card_edgeFinset_add_one hconn
  exact (lt_or_eq_of_le hle).elim (fun _ ↦ Or.inl ⟨hconn, by omega⟩) (fun heq ↦ Or.inr ⟨hconn, heq⟩)

/-- A finite graph is tree-or-unicyclic iff it is connected with cyclomatic number at most `1`. -/
theorem isTreeOrUnicyclic_iff_connected_and_cyclomaticNumber_le_one [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsTreeOrUnicyclic G ↔ G.Connected ∧ G.cyclomaticNumber ≤ 1 := by
  rw [isTreeOrUnicyclic_iff]
  refine ⟨fun ⟨hconn, hle⟩ ↦ ⟨hconn, ?_⟩, fun ⟨hconn, hle⟩ ↦ ⟨hconn, ?_⟩⟩
  · have hadd := hconn.cyclomaticNumber_add_card_verts
    omega
  · have hadd := hconn.cyclomaticNumber_add_card_verts
    omega

/-- Every tree-or-unicyclic graph has cyclomatic number at most `1`. -/
theorem IsTreeOrUnicyclic.cyclomaticNumber_le_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsTreeOrUnicyclic G) : G.cyclomaticNumber ≤ 1 :=
  ((isTreeOrUnicyclic_iff_connected_and_cyclomaticNumber_le_one G).mp hG).2

end TreeOrUnicyclicClass

/-! ### Induced Subgraphs and Bounded Induced Degree -/

section InducedSubgraphs

variable {V : Type*}

/-- Any induced subgraph of a tree-or-unicyclic graph has at most as many edges as vertices. -/
theorem IsTreeOrUnicyclic.card_edgeFinset_induce_le [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsTreeOrUnicyclic G) (S : Finset V) :
    (G.induce (S : Set V)).edgeFinset.card ≤ S.card := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [Finset.card_empty, Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact Sym2.ind fun a _ _ ↦ Finset.notMem_empty a.1 a.2
  obtain ⟨T, hTG, hT⟩ := hG.1.exists_isTree_le
  have hdiff : (G.edgeFinset \ T.edgeFinset).card ≤ 1 := by
    have := Finset.card_sdiff_add_card_eq_card (edgeFinset_mono hTG)
    have := hT.card_edgeFinset; have := hG.2; omega
  have : Nonempty (S : Set V) := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  have hTS_le : (T.induce (S : Set V)).edgeFinset.card + 1 ≤ S.card := by
    have h := (hT.isAcyclic.induce (S : Set V)).ncard_edgeSet_add_one_le_card
    rw [Nat.card_eq_fintype_card, Set.ncard_eq_toFinset_card'] at h
    simpa [edgeFinset] using h
  have hsdiff_le : ((G.induce (S : Set V)).edgeFinset \ (T.induce (S : Set V)).edgeFinset).card ≤
      (G.edgeFinset \ T.edgeFinset).card := by
    refine Finset.card_le_card_of_injOn (Sym2.map Subtype.val) (fun e he ↦ ?_)
      (fun _ _ _ _ heq ↦ Sym2.map.injective Subtype.val_injective heq)
    rw [Finset.mem_coe, Finset.mem_sdiff, mem_edgeFinset, mem_edgeFinset] at he ⊢
    exact Sym2.ind (fun _ _ ↦ by simp) e he
  have := Finset.card_sdiff_add_card_eq_card (edgeFinset_mono (G₂ := G.induce (S : Set V))
    (G₁ := T.induce (S : Set V)) fun _ _ h ↦ hTG h)
  omega

/-- Every connected induced subgraph of a tree-or-unicyclic graph is itself tree-or-unicyclic. -/
theorem IsTreeOrUnicyclic.induce_of_connected [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsTreeOrUnicyclic G) {S : Finset V}
    (hconn : (G.induce (S : Set V)).Connected) :
    IsTreeOrUnicyclic (G.induce (S : Set V)) :=
  ⟨hconn, by simpa [Fintype.card_coe] using hG.card_edgeFinset_induce_le S⟩

private theorem exists_degree_le_two_of_card_edgeFinset_le {W : Type*} [Fintype W] [Nonempty W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hle : H.edgeFinset.card ≤ Fintype.card W) :
    ∃ v : W, H.degree v ≤ 2 := by
  by_contra h; push Not at h
  have hsum : 3 * Fintype.card W ≤ ∑ v : W, H.degree v :=
    (by simp [mul_comm] : 3 * Fintype.card W = ∑ _v : W, 3).trans_le
      (Finset.sum_le_sum fun v _ ↦ h v)
  have := H.sum_degrees_eq_twice_card_edges
  have := Fintype.card_pos (α := W)
  omega

/-- Every nonempty induced subgraph of a tree-or-unicyclic graph contains a vertex of induced
degree at most `2`. -/
theorem IsTreeOrUnicyclic.exists_vertex_degree_le_two [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsTreeOrUnicyclic G)
    {S : Finset V} (hS : S.Nonempty) :
    ∃ (v : V) (hv : v ∈ S), (G.induce (S : Set V)).degree ⟨v, hv⟩ ≤ 2 := by
  have : Nonempty (S : Set V) := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  obtain ⟨⟨v, hv⟩, hdeg⟩ := exists_degree_le_two_of_card_edgeFinset_le (G.induce (S : Set V))
    (by simpa [Fintype.card_coe] using hG.card_edgeFinset_induce_le S)
  exact ⟨v, hv, hdeg⟩

/-- If every connected induced subgraph of `G` is tree-or-unicyclic, then every nonempty induced
subgraph `G[S]` contains a vertex of induced degree at most `2`. -/
theorem exists_vertex_degree_le_two_of_forall_connected_induce
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcomp : ∀ S : Finset V, (G.induce (S : Set V)).Connected →
      IsTreeOrUnicyclic (G.induce (S : Set V)))
    {S : Finset V} (hS : S.Nonempty) :
    ∃ (v : V) (hv : v ∈ S), (G.induce (S : Set V)).degree ⟨v, hv⟩ ≤ 2 := by
  classical
  obtain ⟨x, hx⟩ := hS
  let GS := G.induce (S : Set V)
  let C : Finset V := S.filter (fun u ↦ ∃ hu : u ∈ S, GS.Reachable ⟨x, hx⟩ ⟨u, hu⟩)
  have hxC : x ∈ C := Finset.mem_filter.mpr ⟨hx, hx, Reachable.refl _⟩
  have hCS : C ⊆ S := Finset.filter_subset _ _
  have hCconn : (G.induce (C : Set V)).Connected := by
    refine Connected.mk (nonempty := ⟨⟨x, hxC⟩⟩) fun a b ↦ ?_
    have lift : ∀ u : (C : Set V), (G.induce (C : Set V)).Reachable ⟨x, hxC⟩ u := fun u ↦ by
      obtain ⟨_, ⟨p⟩⟩ := (Finset.mem_filter.mp u.2).2
      refine ⟨(p.map (Embedding.induce (S : Set V)).toHom).induce (C : Set V) fun z hz ↦ ?_⟩
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (Walk.support_map _ p ▸ hz)
      exact Finset.mem_filter.mpr ⟨w.2, w.2, ⟨p.takeUntil w hw⟩⟩
    exact (lift a).symm.trans (lift b)
  have : Nonempty (C : Set V) := ⟨⟨x, hxC⟩⟩
  obtain ⟨⟨v, hvC⟩, hvdeg⟩ := exists_degree_le_two_of_card_edgeFinset_le
    (G.induce (C : Set V)) (hcomp C hCconn).2
  refine ⟨v, hCS hvC, le_of_eq_of_le ?_ hvdeg⟩
  rw [degree, degree]
  refine Finset.card_bij (fun (u : (S : Set V)) hu ↦ ⟨u.1, ?_⟩)
    (fun u hu ↦ ((G.induce (C : Set V)).mem_neighborFinset ⟨v, hvC⟩ _).mpr
      (((G.induce (S : Set V)).mem_neighborFinset ⟨v, hCS hvC⟩ u).mp hu))
    (fun _ _ _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h))
    (fun u hu ↦ ⟨⟨u.1, hCS u.2⟩,
      ((G.induce (S : Set V)).mem_neighborFinset ⟨v, hCS hvC⟩ ⟨u.1, hCS u.2⟩).mpr
        (((G.induce (C : Set V)).mem_neighborFinset ⟨v, hvC⟩ u).mp hu), Subtype.ext rfl⟩)
  obtain ⟨_, hxv⟩ := (Finset.mem_filter.mp hvC).2
  exact Finset.mem_filter.mpr ⟨u.2, u.2,
    hxv.trans (((G.induce (S : Set V)).mem_neighborFinset ⟨v, hCS hvC⟩ u).mp hu).reachable⟩

end InducedSubgraphs

/-! ### Path–Ball Intersections in Tree-or-Unicyclic Graphs -/

section PathBallInter

variable {V : Type*}

private theorem card_subtype_ne [Fintype V] [DecidableEq V] (x : V) :
    Fintype.card {w : V // w ≠ x} + 1 = Fintype.card V := by
  have h : (Finset.univ.erase x).card + 1 = Fintype.card V := by
    rw [Finset.card_erase_add_one (Finset.mem_univ x), Finset.card_univ]
  rw [← h, add_left_inj]
  exact (Fintype.card_of_bijective (f := fun (w : {w : V // w ≠ x}) ↦
    (⟨w.1, Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ w.1⟩⟩ : (Finset.univ.erase x : Set V)))
    ⟨fun _ _ hab ↦ Subtype.ext (by simpa using congrArg Subtype.val hab),
     fun y ↦ ⟨⟨y.1, (Finset.mem_erase.mp y.2).1⟩, rfl⟩⟩).trans (Fintype.card_coe _)

/-- Every finite connected graph admits a shortest-path (BFS) spanning tree rooted at any
vertex `w`, preserving all distances from `w`. -/
theorem Connected.exists_isTree_le_dist_eq [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (w : V) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ u : V, T.dist w u = G.dist w u := by
  have := Fintype.ofFinite V
  classical
  have hparent : ∀ u : V, u ≠ w → ∃ p : V, G.Adj u p ∧ G.dist w p + 1 = G.dist w u := by
    intro u hu
    obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist u w
    rw [dist_comm] at hq
    cases q with
    | nil => exact absurd rfl hu
    | @cons _ p _ hadj q' =>
      refine ⟨p, hadj, ?_⟩
      simp only [Walk.length_cons] at hq
      have : G.dist w p ≤ q'.length := by rw [dist_comm]; exact dist_le q'
      have htri := hadj.symm.reachable.dist_triangle_right w
      rw [dist_eq_one_iff_adj.mpr hadj.symm] at htri; omega
  choose parent hparent_adj hparent_dist using hparent
  let T : SimpleGraph V :=
    { Adj := fun a b ↦ (∃ ha : a ≠ w, parent a ha = b) ∨ (∃ hb : b ≠ w, parent b hb = a)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun a h ↦ by
        rcases h with ⟨ha, hpa⟩ | ⟨ha, hpa⟩ <;> exact (hparent_adj a ha).ne hpa.symm⟩ }
  have hTG : T ≤ G := fun a b hab ↦
    hab.elim (fun ⟨ha, h⟩ ↦ h ▸ hparent_adj a ha) (fun ⟨hb, h⟩ ↦ h ▸ (hparent_adj b hb).symm)
  have hdist_le : ∀ d : ℕ, ∀ u : V, G.dist w u = d → T.Reachable w u ∧ T.dist w u ≤ d := by
    intro d; induction d with
    | zero => intro u hu; rw [(hG.dist_eq_zero_iff.mp hu).symm]; exact ⟨Reachable.refl w, by simp⟩
    | succ d ih =>
      intro u hu
      have huw : u ≠ w := fun h ↦ by rw [h] at hu; simp at hu
      obtain ⟨hr_p, hd_p⟩ := ih (parent u huw) (by have := hparent_dist u huw; omega)
      have hadjT : T.Adj (parent u huw) u := Or.inr ⟨huw, rfl⟩
      have htri := hadjT.reachable.dist_triangle_right w
      rw [dist_eq_one_iff_adj.mpr hadjT] at htri
      exact ⟨hr_p.trans hadjT.reachable, by omega⟩
  have hTconn : T.Connected := Connected.mk (nonempty := ⟨w⟩) fun u v ↦
    (hdist_le (G.dist w u) u rfl).1.symm.trans (hdist_le (G.dist w v) v rfl).1
  have hTedges : T.edgeFinset.card + 1 ≤ Fintype.card V := by
    have hsub : T.edgeFinset ⊆ Finset.univ.image
        (fun u : {u : V // u ≠ w} ↦ s(u.1, parent u.1 u.2)) := fun e he ↦ by
      rw [mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_edgeSet] at he
        rcases he with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
        · exact Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_univ _, Sym2.eq_swap⟩
    have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_univ] at hle; have := card_subtype_ne w; omega
  exact ⟨T, hTG, (isTree_iff_connected_and_card_edgeFinset_add_one T).mpr
    ⟨hTconn, le_antisymm hTedges (connected_card_le_card_edgeFinset_add_one hTconn)⟩,
    fun u ↦ le_antisymm (hdist_le (G.dist w u) u rfl).2 ((hTconn w u).dist_anti hTG)⟩

private theorem path_of_list_chain_nodup {G : SimpleGraph V} {p : List V}
    (hnodup : p.Nodup) (hchain : p.IsChain G.Adj) :
    ∀ (d i : ℕ) (hi : i + d < p.length),
      ∃ q : G.Walk p[i] p[i + d],
        q.length = d ∧ q.IsPath ∧
        ∀ x ∈ q.support, ∃ k, i ≤ k ∧ k ≤ i + d ∧ ∃ hk : k < p.length, p[k] = x
  | 0, i, hi => ⟨Walk.nil, rfl, Walk.IsPath.nil, fun x hx ↦
      ⟨i, le_rfl, le_rfl, hi, (List.mem_singleton.mp (Walk.support_nil ▸ hx)).symm⟩⟩
  | d + 1, i, hi => by
    obtain ⟨q, hqlen, hqpath, hqsupp⟩ :=
      path_of_list_chain_nodup hnodup hchain d (i + 1) (by omega)
    have hadj : G.Adj p[i] p[i + 1] := (List.isChain_iff_getElem.mp hchain) i (by omega)
    have hnotmem : p[i] ∉ q.support := fun hmem ↦ by
      obtain ⟨k, hki, _, hk, hpk⟩ := hqsupp p[i] hmem
      have hidx := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnodup)
        (a₁ := ⟨k, hk⟩) (a₂ := ⟨i, by omega⟩) hpk)
      dsimp at hidx; omega
    refine ⟨(Walk.cons hadj q).copy rfl (by congr 1; omega), by simp [hqlen],
      (Walk.isPath_copy _ _ _).mpr (Walk.IsPath.cons hqpath hnotmem), fun x hx ↦ ?_⟩
    rw [Walk.support_copy, Walk.support_cons, List.mem_cons] at hx
    exact hx.elim (fun h ↦ ⟨i, le_rfl, by omega, by omega, h.symm⟩) fun hx ↦
      let ⟨k, hki, hkd, hk, hpk⟩ := hqsupp x hx
      ⟨k, by omega, by omega, hk, hpk⟩

/-- In a tree `T`, a simple path `p` intersects any closed ball `closedBall T w r` in at most
`2 * r + 1` vertices. -/
theorem IsTree.card_path_inter_closedBall_le [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (w : V) (r : ℕ)
    (p : List V) (hnodup : p.Nodup) (hchain : p.IsChain T.Adj) :
    (p.toFinset ∩ closedBall T w r).card ≤ 2 * r + 1 := by
  let I : Finset (Fin p.length) := Finset.univ.filter (fun i ↦ p[i] ∈ closedBall T w r)
  have hcard_eq : (p.toFinset ∩ closedBall T w r).card = I.card := by
    refine Eq.symm (Finset.card_bij (fun (i : Fin p.length) _ ↦ p[i])
      (fun i hi ↦ Finset.mem_inter.mpr
        ⟨List.mem_toFinset.mpr (List.getElem_mem i.2), (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ hij ↦ (List.nodup_iff_injective_getElem.mp hnodup) hij) fun x hx ↦ ?_)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (Finset.mem_inter.mp hx).1)
    exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hx).2⟩, rfl⟩
  rw [hcard_eq]
  rcases I.eq_empty_or_nonempty with hI0 | hI
  · simp [hI0]
  let iMin := I.min' hI; let iMax := I.max' hI
  have hmin_le_max : iMin.1 ≤ iMax.1 := Finset.min'_le I iMax (Finset.max'_mem I hI)
  have hI_le : I.card ≤ iMax.1 - iMin.1 + 1 := by
    have hle := Finset.card_le_card (s := I.image Fin.val) (t := Finset.Icc iMin.1 iMax.1)
      fun _ hk ↦ let ⟨j, hj, heq⟩ := Finset.mem_image.mp hk
        heq ▸ Finset.mem_Icc.mpr ⟨Finset.min'_le I j hj, Finset.le_max' I j hj⟩
    rw [Finset.card_image_of_injective I Fin.val_injective, Nat.card_Icc] at hle; omega
  obtain ⟨q, hqlen, hqpath, _⟩ :=
    path_of_list_chain_nodup hnodup hchain (iMax.1 - iMin.1) iMin.1 (by omega)
  let q₀ : T.Walk p[iMin.1] p[iMax.1] := q.copy rfl (by congr 1; omega)
  obtain ⟨s, hspath, hsdist⟩ := hT.connected.exists_path_of_dist p[iMin.1] p[iMax.1]
  have hlen_eq : q₀.length = s.length :=
    congrArg (fun x : T.Path p[iMin.1] p[iMax.1] ↦ x.1.length)
      ((hT.isAcyclic.subsingleton_path p[iMin.1] p[iMax.1]).elim
        ⟨q₀, (Walk.isPath_copy _ _ _).mpr hqpath⟩ ⟨s, hspath⟩)
  have hdist_eq : iMax.1 - iMin.1 = T.dist p[iMin.1] p[iMax.1] := by
    rw [← hsdist, ← hlen_eq]; simp [q₀, hqlen]
  have hmin_ball : T.dist w p[iMin.1] ≤ r :=
    (mem_closedBall.mp (Finset.mem_filter.mp (Finset.min'_mem I hI)).2).2
  have hmax_ball : T.dist w p[iMax.1] ≤ r :=
    (mem_closedBall.mp (Finset.mem_filter.mp (Finset.max'_mem I hI)).2).2
  have htri : T.dist p[iMin.1] p[iMax.1] ≤ T.dist p[iMin.1] w + T.dist w p[iMax.1] :=
    hT.connected.dist_triangle
  rw [@dist_comm _ T p[iMin.1] w] at htri; omega

private theorem exists_append_isChain_of_card_sdiff_le_one [Fintype V] [DecidableEq V]
    {G T : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hdiff : (G.edgeFinset \ T.edgeFinset).card ≤ 1)
    {p : List V} (hnodup : p.Nodup) (hchain : p.IsChain G.Adj) :
    ∃ p₁ p₂ : List V,
      p = p₁ ++ p₂ ∧ p₁.Nodup ∧ p₁.IsChain T.Adj ∧ p₂.Nodup ∧ p₂.IsChain T.Adj := by
  let bad : Finset ℕ := (Finset.range (p.length - 1)).filter
    (fun i ↦ ∃ hi : i + 1 < p.length, ¬T.Adj p[i] p[i + 1])
  have hbad_sub : ∀ i ∈ bad, ∀ j ∈ bad, i = j := by
    intro i hi j hj
    obtain ⟨_, hi_lt, hi_nadj⟩ := Finset.mem_filter.mp hi
    obtain ⟨_, hj_lt, hj_nadj⟩ := Finset.mem_filter.mp hj
    have hmem : ∀ a (ha : a + 1 < p.length), ¬T.Adj p[a] p[a + 1] →
        s(p[a], p[a + 1]) ∈ G.edgeFinset \ T.edgeFinset := fun a ha hn ↦ by
      rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeFinset, mem_edgeSet, mem_edgeSet]
      exact ⟨(List.isChain_iff_getElem.mp hchain) a ha, hn⟩
    rcases Sym2.eq_iff.mp (Finset.card_le_one.mp hdiff _ (hmem i hi_lt hi_nadj)
      _ (hmem j hj_lt hj_nadj)) with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnodup)
        (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) h1)
    · have hidx1 := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnodup)
        (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j + 1, hj_lt⟩) h1)
      have hidx2 := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnodup)
        (a₁ := ⟨i + 1, hi_lt⟩) (a₂ := ⟨j, by omega⟩) h2)
      dsimp at hidx1 hidx2; omega
  rcases bad.eq_empty_or_nonempty with hbad | ⟨k, hk⟩
  · refine ⟨p, [], by simp, hnodup, List.isChain_iff_getElem.mpr fun i hi ↦
      by_contra fun hnadj ↦ Finset.notMem_empty i (hbad ▸ Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hi, hnadj⟩), List.nodup_nil, List.isChain_nil⟩
  · refine ⟨p.take (k + 1), p.drop (k + 1), (List.take_append_drop (k + 1) p).symm,
      hnodup.take, List.isChain_iff_getElem.mpr fun i hi ↦ ?_,
      hnodup.drop, List.isChain_iff_getElem.mpr fun i hi ↦ ?_⟩
    · simp only [List.length_take, lt_min_iff] at hi; simp only [List.getElem_take]
      exact by_contra fun hnadj ↦ by
        have := hbad_sub i (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), hi.2, hnadj⟩) k hk
        omega
    · simp only [List.length_drop] at hi; simp only [List.getElem_drop]
      exact by_contra fun hnadj ↦ by
        have := hbad_sub (k + 1 + i) (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by omega, by simpa [Nat.add_assoc] using hnadj⟩) k hk
        omega

/-- In a tree-or-unicyclic graph `G`, any simple path `p` intersects any closed ball
`closedBall G w r` in at most `4 * r + 2` vertices. -/
theorem IsTreeOrUnicyclic.card_path_inter_closedBall_le [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsTreeOrUnicyclic G)
    (w : V) (r : ℕ) (p : List V) (hnodup : p.Nodup) (hchain : p.IsChain G.Adj) :
    (p.toFinset ∩ closedBall G w r).card ≤ 4 * r + 2 := by
  classical
  obtain ⟨T, hTG, hT, hTdist⟩ := Connected.exists_isTree_le_dist_eq hG.1 w
  have hball : closedBall G w r = closedBall T w r := by
    ext u; simp only [mem_closedBall, hTdist u]
    exact ⟨fun ⟨_, hd⟩ ↦ ⟨hT.connected w u, hd⟩, fun ⟨_, hd⟩ ↦ ⟨hG.1 w u, hd⟩⟩
  have hdiff : (G.edgeFinset \ T.edgeFinset).card ≤ 1 := by
    have := Finset.card_sdiff_add_card_eq_card (edgeFinset_mono hTG)
    have := hT.card_edgeFinset; have := hG.2; omega
  obtain ⟨p₁, p₂, hp_eq, hnd₁, hch₁, hnd₂, hch₂⟩ :=
    exists_append_isChain_of_card_sdiff_le_one hdiff hnodup hchain
  rw [hball, hp_eq, List.toFinset_append, Finset.union_inter_distrib_right]
  have h₁ := IsTree.card_path_inter_closedBall_le hT w r p₁ hnd₁ hch₁
  have h₂ := IsTree.card_path_inter_closedBall_le hT w r p₂ hnd₂ hch₂
  exact (Finset.card_union_le _ _).trans (by omega)

end PathBallInter

end Papers.arxiv_2610_25391
