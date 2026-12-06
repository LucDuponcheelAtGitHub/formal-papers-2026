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
public import Papers.arxiv_2604_25829.P5Operations
public import Papers.arxiv_2604_25829.P5TriangulationDegrees
public import Papers.arxiv_2604_25829.P5Cuts
public import Papers.arxiv_2604_25829.P5EightVertexTriangulations

import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski

/-!
# Classification of Small Triangulations and Lemma 4.2 (`\label{>9tr>indP5}`)

Formalizes **Lemma 4.2 (`\label{>9tr>indP5}`)** (`main.tex:977-983`) and the completeness of the
`8`-vertex $P_5^{\mathrm{ind}}$-free planar triangulation list (`Figure \ref{fig:8trnoP5}`) under
standard Lean axioms:
* Reusable Wagner-planarity minor-refutation helpers `not_k33_branch_sets` and
  `not_k5_branch_sets`.
* Non-separating triangle reduction lemmas `degThree_delete_triangulation` and
  `degFour_operationDFour_triangulation`, showing that reversing degree-$3$ vertex deletion or
  operation $D_4$ on a planar triangulation always attaches along non-separating facial triangles.
* Kernel-verified `4 -> 5 -> 6 -> 7 -> 8 -> 9` step tree proving
  `exists_iso_fig4Triangulation_of_eight` (every $8$-vertex $P_5^{\mathrm{ind}}$-free planar
  triangulation is isomorphic to one of `{A, C, D, E, F}`) and
  `not_isInducedSubgraphFree_pathFive_of_nine` (no $9$-vertex planar triangulation is
  $P_5^{\mathrm{ind}}$-free).
* Strong induction via degree-$3$ deletion, $D_4$, and $D_5$ (`P5Operations.lean`) yielding
  **`triangulation_ge_nine_not_isInducedSubgraphFree_pathFive`** for all `9 ≤ Nat.card V`, together
  with corollary `ncard_edgeSet_le_three_mul_sub_seven_of_ge_nine`.

## Main declarations

* `not_k33_branch_sets`, `not_k5_branch_sets`.
* `degThree_delete_triangulation`, `degFour_operationDFour_triangulation`.
* `exists_iso_fig4Triangulation_of_eight`,
  `triangulation_ge_nine_not_isInducedSubgraphFree_pathFive`,
  `ncard_edgeSet_le_three_mul_sub_seven_of_ge_nine`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2604.25829, Section 4):
* Lines 844–983 (`Figure \ref{fig:8trnoP5}`, `Lemma \ref{>9tr>indP5}`):
  `exists_iso_fig4Triangulation_of_eight`,
  `triangulation_ge_nine_not_isInducedSubgraphFree_pathFive`,
  `ncard_edgeSet_le_three_mul_sub_seven_of_ge_nine`.

## Formalization notes

None.
-/

public section

open Equiv SimpleGraph

namespace Papers.arxiv_2604_25829

/-! ### 1. Reusable $K_{3,3}$ and $K_5$ Branch-Set Minor Refutations -/

section MinorBranchHelpers

/-- No topologically planar graph admits six pairwise disjoint nonempty connected branch sets
`L 0, L 1, L 2` and `R 0, R 1, R 2` with an edge between every `L i` and `R j` ($K_{3,3}$ minor). -/
theorem not_k33_branch_sets {V : Type*} {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) (L R : Fin 3 → Set V)
    (hneL : ∀ i, (L i).Nonempty) (hneR : ∀ j, (R j).Nonempty)
    (hconnL : ∀ i, (G.induce (L i)).Connected) (hconnR : ∀ j, (G.induce (R j)).Connected)
    (hdisjLL : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (L i₁) (L i₂))
    (hdisjRR : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (R j₁) (R j₂))
    (hdisjLR : ∀ i j, Disjoint (L i) (R j))
    (hadj : ∀ i j, ∃ u ∈ L i, ∃ v ∈ R j, G.Adj u v) : False := by
  let M : Fin 3 ⊕ Fin 3 → Set V
    | .inl i => L i
    | .inr j => R j
  apply hpl.not_isMinor_completeBipartiteGraph_fin3
  rw [isMinor_iff]
  refine ⟨M, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro (i | j)
    · exact hneL i
    · exact hneR j
  · rintro (i | j)
    · exact hconnL i
    · exact hconnR j
  · rintro (i₁ | j₁) (i₂ | j₂) hne
    · exact hdisjLL i₁ i₂ fun h ↦ hne (congrArg Sum.inl h)
    · exact hdisjLR i₁ j₂
    · exact (hdisjLR i₂ j₁).symm
    · exact hdisjRR j₁ j₂ fun h ↦ hne (congrArg Sum.inr h)
  · rintro (i₁ | j₁) (i₂ | j₂) h
    · simp at h
    · exact hadj i₁ j₂
    · obtain ⟨u, hu, v, hv, huv⟩ := hadj i₂ j₁
      exact ⟨v, hv, u, hu, huv.symm⟩
    · simp at h

/-- No finite topologically planar graph admits five pairwise disjoint nonempty connected branch
sets `B 0 .. B 4` with an edge between every `B i` and `B j` for `i < j` ($K_5$ minor). -/
theorem not_k5_branch_sets {V : Type*} [Finite V] {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) (B : Fin 5 → Set V)
    (hne : ∀ i, (B i).Nonempty)
    (hconn : ∀ i, (G.induce (B i)).Connected)
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hadj : ∀ i j, i < j → ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v) : False := by
  have hwp : G.IsWagnerPlanar := (isTopologicallyPlanar_iff_isWagnerPlanar G).mp hpl
  apply hwp.not_isMinor_completeGraph_fin5
  rw [isMinor_iff]
  refine ⟨B, (isMinorModel_iff _ _ _).mpr ⟨hne, hconn, hdisj, fun {i j} hij ↦ ?_⟩⟩
  have hne_ij : i ≠ j := by rwa [top_adj] at hij
  rcases lt_or_gt_of_ne hne_ij with hlt | hgt
  · exact hadj i j hlt
  · obtain ⟨u, hu, v, hv, huv⟩ := hadj j i hgt
    exact ⟨v, hv, u, hu, huv.symm⟩

end MinorBranchHelpers

/-! ### 2. Non-Separating Triangle Reductions for Degree-$3$ Deletion and $D_4$ -/

section NonSeparatingReduction

/-- Graph obtained by deleting vertex `u : V` on `{t : V // t ≠ u}`, with exposed adjacency. -/
@[expose] def deleteVertGraph {V : Type*} (G : SimpleGraph V) (u : V) :
    SimpleGraph {t : V // t ≠ u} where
  Adj a b := G.Adj a.1 b.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h⟩

instance instDecidableRelDeleteVertGraphAdj {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) : DecidableRel (deleteVertGraph G u).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (G.Adj a.1 b.1))

private def deleteVertIsoInduce {V : Type*} (G : SimpleGraph V) (u : V) :
    deleteVertGraph G u ≃g G.induce ({u}ᶜ : Set V) where
  toEquiv := Equiv.refl _
  map_rel_iff' := induce_adj

private lemma deleteVertGraph_ncard_edgeSet {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (deleteVertGraph G u).edgeSet.ncard + G.degree u = G.edgeSet.ncard := by
  classical
  let G' := deleteVertGraph G u
  let embU : V ↪ Sym2 V := ⟨fun w ↦ s(u, w), fun a b h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl⟩
  let embG' : Sym2 {t : V // t ≠ u} ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let E₁ : Finset (Sym2 V) := (G.neighborFinset u).map embU
  let E₂ : Finset (Sym2 V) := G'.edgeFinset.map embG'
  have hdisj : Disjoint E₁ E₂ := by
    refine Finset.disjoint_left.mpr fun e h1 h2 ↦ ?_
    rcases Finset.mem_map.mp h1 with ⟨w, _, rfl⟩
    rcases Finset.mem_map.mp h2 with ⟨e', _, heq⟩
    induction e' using Sym2.ind with | _ a b =>
    change s(a.1, b.1) = s(u, w) at heq
    rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨_, hb⟩
    · exact a.2 ha
    · exact b.2 hb
  have hunion : G.edgeFinset = E₁ ∪ E₂ := by
    ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_union, E₁, E₂, Finset.mem_map,
      mem_neighborFinset, embU, embG', Function.Embedding.coeFn_mk]
    constructor
    · intro hxy
      by_cases hxu : x = u
      · subst hxu; exact Or.inl ⟨y, hxy, rfl⟩
      · by_cases hyu : y = u
        · subst hyu; exact Or.inl ⟨x, hxy.symm, Sym2.eq_swap⟩
        · exact Or.inr ⟨s(⟨x, hxu⟩, ⟨y, hyu⟩), by rw [mem_edgeSet]; exact hxy, rfl⟩
    · rintro (⟨w, huw, heq⟩ | ⟨e', he', heq⟩)
      · rcases Sym2.eq_iff.mp heq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huw
        · exact huw.symm
      · induction e' using Sym2.ind with | _ a b =>
        rw [mem_edgeSet] at he'
        change s(a.1, b.1) = s(x, y) at heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact he'
        · exact he'.symm
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_map, Finset.card_map, card_neighborFinset_eq_degree,
    ← G'.coe_edgeFinset, Set.ncard_coe_finset, Nat.add_comm]

private lemma walk_induce_avoid_u {V : Type*} {G : SimpleGraph V} {u : V} {X : Set V}
    (huX : u ∈ Xᶜ) (hu_iso : ∀ z : ↥Xᶜ, ¬ (G.induce Xᶜ).Adj ⟨u, huX⟩ z) :
    ∀ {p q : ↥Xᶜ} (w : (G.induce Xᶜ).Walk p q), p.1 ≠ u → ∀ r ∈ w.support, r.1 ≠ u
  | p, _, .nil, hp, r, hr => by
    rw [Walk.support_nil, List.mem_singleton] at hr
    exact hr ▸ hp
  | p, _, .cons hadj w', hp, r, hr => by
    rw [Walk.support_cons, List.mem_cons] at hr
    rcases hr with rfl | hr'
    · exact hp
    · refine walk_induce_avoid_u huX hu_iso w' ?_ r hr'
      intro hbu
      exact hu_iso p (by
        have hsym := hadj.symm
        rwa [show (⟨u, huX⟩ : ↥Xᶜ) = _ from Subtype.ext hbu.symm])

/-- Deleting a degree-$3$ vertex `u` from a planar triangulation `G` on `5 ≤ Nat.card V` vertices
yields a planar triangulation `deleteVertGraph G u` in which `N_G(u)` is a non-separating
triangle. -/
theorem degThree_delete_triangulation {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) (hV : 5 ≤ Nat.card V)
    (hedge : G.edgeSet.ncard = 3 * Nat.card V - 6) {u : V} (hdeg : G.degree u = 3) :
    let G' := deleteVertGraph G u
    G'.IsTopologicallyPlanar ∧
    G'.edgeSet.ncard = 3 * Nat.card {t : V // t ≠ u} - 6 ∧
    (G.IsInducedSubgraphFree (pathGraph 5) → G'.IsInducedSubgraphFree (pathGraph 5)) ∧
    ∃ a' b' c' : {t : V // t ≠ u},
      a' ≠ b' ∧ a' ≠ c' ∧ b' ≠ c' ∧
      G'.Adj a' b' ∧ G'.Adj b' c' ∧ G'.Adj c' a' ∧
      (G'.induce ({a', b', c'} : Set {t : V // t ≠ u})ᶜ).Connected ∧
      ∀ t : {t : V // t ≠ u}, G.Adj u t.1 ↔ t = a' ∨ t = b' ∨ t = c' := by
  classical
  intro G'
  have hpl' : G'.IsTopologicallyPlanar :=
    (deleteVertIsoInduce G u).isTopologicallyPlanar_iff.mpr (hpl.induce _)
  have hcard' : Nat.card {t : V // t ≠ u} = Nat.card V - 1 := operation_natCard_verts u
  have hedge_sum := deleteVertGraph_ncard_edgeSet G u
  rw [hdeg] at hedge_sum
  have hedge' : G'.edgeSet.ncard = 3 * Nat.card {t : V // t ≠ u} - 6 := by
    rw [hcard']; change (deleteVertGraph G u).edgeSet.ncard = _; omega
  have hfree' : G.IsInducedSubgraphFree (pathGraph 5) → G'.IsInducedSubgraphFree (pathGraph 5) :=
    fun hf ↦ ((deleteVertIsoInduce G u).isInducedSubgraphFree_iff_left (pathGraph 5)).mpr
      (hf.induce _)
  obtain ⟨P, htri⟩ := exists_planarRotation_triangular_of_triangulation hpl (by omega) hedge
  obtain ⟨seq0, hseq_inj, hseq_range, hcyc0⟩ :=
    exists_cyclic_neighbors_of_triangularRotation htri (by omega : 1 ≤ G.degree u)
  let seq : Fin 3 → V := fun i ↦ seq0 ⟨i.1, by omega⟩
  have hinj : Function.Injective seq := fun i j h ↦
    Fin.ext (congrArg (fun x : Fin (G.degree u) ↦ x.1) (hseq_inj h))
  have hN : G.neighborSet u = {seq 0, seq 1, seq 2} := by
    rw [hseq_range]
    ext t
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, seq]
    constructor
    · rintro ⟨⟨k, hk⟩, rfl⟩
      have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk3 with rfl | rfl | rfl <;> tauto
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨0, by omega⟩, rfl⟩
      · exact ⟨⟨1, by omega⟩, rfl⟩
      · exact ⟨⟨2, by omega⟩, rfl⟩
  have hu_adj : ∀ i : Fin 3, G.Adj u (seq i) := fun i ↦ by
    rw [← mem_neighborSet, hN]; fin_cases i <;> simp
  have hcyc : ∀ i : Fin 3, G.Adj (seq i) (seq (i + 1)) := fun i ↦ by
    have h := hcyc0 ⟨i.1, by omega⟩
    have hmod : (⟨(i.1 + 1) % G.degree u, Nat.mod_lt _ (by omega)⟩ : Fin (G.degree u)) =
        ⟨(i + 1).1, by omega⟩ := Fin.ext (by
      change (i.1 + 1) % G.degree u = (i.1 + 1 % 3) % 3
      rw [hdeg])
    simpa only [seq, hmod] using h
  let a' : {t : V // t ≠ u} := ⟨seq 0, (hu_adj 0).ne.symm⟩
  let b' : {t : V // t ≠ u} := ⟨seq 1, (hu_adj 1).ne.symm⟩
  let c' : {t : V // t ≠ u} := ⟨seq 2, (hu_adj 2).ne.symm⟩
  have hab' : a' ≠ b' := fun h ↦ hinj.ne (by decide : (0 : Fin 3) ≠ 1) (congrArg Subtype.val h)
  have hac' : a' ≠ c' := fun h ↦ hinj.ne (by decide : (0 : Fin 3) ≠ 2) (congrArg Subtype.val h)
  have hbc' : b' ≠ c' := fun h ↦ hinj.ne (by decide : (1 : Fin 3) ≠ 2) (congrArg Subtype.val h)
  refine ⟨hpl', hedge', hfree', a', b', c', hab', hac', hbc', hcyc 0, hcyc 1, hcyc 2, ?_, ?_⟩
  · by_contra hnc'
    let T' : Set {t : V // t ≠ u} := {a', b', c'}
    have hT'_le : T'.ncard ≤ 3 := (Set.ncard_insert_le _ _).trans
      (Nat.add_le_add_right ((Set.ncard_insert_le _ _).trans
        (Nat.add_le_add_right (Set.ncard_singleton _).le 1)) 1)
    have hT'c_pos : 0 < (T'ᶜ : Set {t : V // t ≠ u}).ncard := by
      have hsum := Set.ncard_add_ncard_compl T'
      omega
    obtain ⟨w₀, hw₀T'⟩ := Set.nonempty_of_ncard_ne_zero (by omega : T'ᶜ.ncard ≠ 0)
    have hnp' : ¬ (G'.induce T'ᶜ).Preconnected := fun hp ↦
      hnc' ((connected_iff _).mpr ⟨hp, ⟨⟨w₀, hw₀T'⟩⟩⟩)
    simp only [Preconnected, not_forall] at hnp'
    obtain ⟨q₁, q₂, hnr'⟩ := hnp'
    let X : Set V := {seq 0, seq 1, seq 2}
    have hX3 : X.ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by
          simp [hinj.ne (by decide : (0 : Fin 3) ≠ 1), hinj.ne (by decide : (0 : Fin 3) ≠ 2)]),
        Set.ncard_pair (hinj.ne (by decide : (1 : Fin 3) ≠ 2))]
    have huX : u ∈ Xᶜ := fun h ↦ by
      change u ∈ {seq 0, seq 1, seq 2} at h
      rw [← hN] at h; exact G.loopless.irrefl u h
    have hqX : ∀ q : ↥T'ᶜ, q.1.1 ∈ Xᶜ := fun q hq ↦ q.2 (by
      simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      simp only [T', Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases hq with h | h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr (Subtype.ext h)))
    have hu_iso : ∀ z : ↥Xᶜ, ¬ (G.induce Xᶜ).Adj ⟨u, huX⟩ z := fun z hz ↦ by
      have hadj : G.Adj u z.1 := induce_adj.mp hz
      have hmemX : z.1 ∈ X := by
        change z.1 ∈ {seq 0, seq 1, seq 2}
        rw [← hN]; exact (mem_neighborSet _ _ _).mpr hadj
      exact z.2 hmemX
    let cu := (G.induce Xᶜ).connectedComponentMk ⟨u, huX⟩
    let c₁ := (G.induce Xᶜ).connectedComponentMk ⟨q₁.1.1, hqX q₁⟩
    let c₂ := (G.induce Xᶜ).connectedComponentMk ⟨q₂.1.1, hqX q₂⟩
    have hcu1 : cu ≠ c₁ := fun h ↦ by
      obtain ⟨w⟩ := ConnectedComponent.exact h.symm
      exact walk_induce_avoid_u huX hu_iso w q₁.1.2 ⟨u, huX⟩ (Walk.end_mem_support w) rfl
    have hcu2 : cu ≠ c₂ := fun h ↦ by
      obtain ⟨w⟩ := ConnectedComponent.exact h.symm
      exact walk_induce_avoid_u huX hu_iso w q₂.1.2 ⟨u, huX⟩ (Walk.end_mem_support w) rfl
    have hc12 : c₁ ≠ c₂ := fun h ↦ by
      obtain ⟨w⟩ := ConnectedComponent.exact h
      have hno_u := walk_induce_avoid_u huX hu_iso w q₁.1.2
      have hlift : ∀ {r s : ↥Xᶜ} (p : (G.induce Xᶜ).Walk r s)
          (havoid : ∀ z ∈ p.support, z.1 ≠ u)
          (hrT : (⟨r.1, havoid r (Walk.start_mem_support p)⟩ : {t : V // t ≠ u}) ∈ T'ᶜ)
          (hsT : (⟨s.1, havoid s (Walk.end_mem_support p)⟩ : {t : V // t ≠ u}) ∈ T'ᶜ),
          (G'.induce T'ᶜ).Reachable ⟨⟨r.1, _⟩, hrT⟩ ⟨⟨s.1, _⟩, hsT⟩ := by
        intro r s p
        induction p with
        | nil => intro _ _ _; exact Reachable.refl _
        | @cons a b c hab p' ih =>
          intro havoid haT hcT
          have hb_ne : b.1 ≠ u := havoid b (by simp)
          have hbT : (⟨b.1, hb_ne⟩ : {t : V // t ≠ u}) ∈ T'ᶜ := fun hb_in ↦ b.2 (by
            simp only [T', Set.mem_insert_iff, Set.mem_singleton_iff] at hb_in
            simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff]
            rcases hb_in with h1 | h1 | h1
            · exact Or.inl (congrArg Subtype.val h1)
            · exact Or.inr (Or.inl (congrArg Subtype.val h1))
            · exact Or.inr (Or.inr (congrArg Subtype.val h1)))
          have hstep : (G'.induce T'ᶜ).Adj ⟨⟨a.1, _⟩, haT⟩ ⟨⟨b.1, hb_ne⟩, hbT⟩ :=
            induce_adj.mpr (induce_adj.mp hab)
          exact hstep.reachable.trans (ih (fun z hz ↦ havoid z (by simp [hz])) hbT hcT)
      have hreach := hlift w hno_u q₁.2 q₂.2
      exact hnr' hreach
    have hncX : ¬ (G.induce Xᶜ).Connected := fun hconn ↦
      hcu1 (ConnectedComponent.sound (hconn.preconnected _ _))
    have h3 : G.IsVertexConnected 3 :=
      isVertexConnected_three_of_ncard_edgeSet_eq hpl (by omega) hedge
    have htwo := obs2_ncard_components_eq_two_of_planar_cut hpl h3 (by decide) hX3 hncX
    let f3 : Fin 3 → (G.induce Xᶜ).ConnectedComponent := ![cu, c₁, c₂]
    have hf3_inj : Function.Injective f3 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        dsimp only [f3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hij
      all_goals first | rfl | exact False.elim (hcu1 hij) | exact False.elim (hcu1 hij.symm) |
        exact False.elim (hcu2 hij) | exact False.elim (hcu2 hij.symm) |
        exact False.elim (hc12 hij) | exact False.elim (hc12 hij.symm)
    have hge3 : 3 ≤ Nat.card (G.induce Xᶜ).ConnectedComponent := by
      simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f3 hf3_inj
    omega
  · intro t
    rw [← mem_neighborSet, hN]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.elim (fun h0 ↦ Or.inl (Subtype.ext h0)) fun h' ↦
        h'.elim (fun h1 ↦ Or.inr (Or.inl (Subtype.ext h1)))
          (fun h2 ↦ Or.inr (Or.inr (Subtype.ext h2))),
      fun h ↦ h.elim (fun h0 ↦ Or.inl (congrArg Subtype.val h0)) fun h' ↦
        h'.elim (fun h1 ↦ Or.inr (Or.inl (congrArg Subtype.val h1)))
          (fun h2 ↦ Or.inr (Or.inr (congrArg Subtype.val h2)))⟩

private lemma operationDFour_triangle_nonsep {V : Type*} [Finite V] {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) {u : V} {x' y' z' w' : {t : V // t ≠ u}}
    (hxy : x' ≠ y') (hxz : x' ≠ z') (hxw : x' ≠ w')
    (hyz : y' ≠ z') (hyw : y' ≠ w') (hzw : z' ≠ w')
    (hux : G.Adj u x'.1) (huy : G.Adj u y'.1) (huz : G.Adj u z'.1)
    (h3' : (operationDFour G u x'.1 z'.1).IsVertexConnected 3) :
    ((operationDFour G u x'.1 z'.1).induce
      ({x', y', z'} : Set {t : V // t ≠ u})ᶜ).Connected := by
  classical
  let G' := operationDFour G u x'.1 z'.1
  let T : Set {t : V // t ≠ u} := {x', y', z'}
  have hT3 : T.ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hxy, hxz]), Set.ncard_pair hyz]
  have hw'T : w' ∈ Tᶜ := by simp [T, hxw.symm, hyw.symm, hzw.symm]
  by_contra hnc
  let H₁ := (G'.induce Tᶜ).connectedComponentMk ⟨w', hw'T⟩
  have hnp : ¬ (G'.induce Tᶜ).Preconnected := fun hp ↦
    hnc ((connected_iff _).mpr ⟨hp, ⟨⟨w', hw'T⟩⟩⟩)
  simp only [Preconnected, not_forall] at hnp
  obtain ⟨a₀, b₀, hnr⟩ := hnp
  obtain ⟨H₂, hH₂⟩ : ∃ H₂ : (G'.induce Tᶜ).ConnectedComponent, H₂ ≠ H₁ := by
    by_cases ha : (G'.induce Tᶜ).connectedComponentMk a₀ = H₁
    · exact ⟨(G'.induce Tᶜ).connectedComponentMk b₀,
        fun hb ↦ hnr (ConnectedComponent.exact (ha.trans hb.symm))⟩
    · exact ⟨(G'.induce Tᶜ).connectedComponentMk a₀, ha⟩
  let compSet (H : (G'.induce Tᶜ).ConnectedComponent) : Set V :=
    {v : V | ∃ hv : v ≠ u, ∃ hvT : (⟨v, hv⟩ : {t : V // t ≠ u}) ∈ Tᶜ,
      (G'.induce Tᶜ).connectedComponentMk ⟨⟨v, hv⟩, hvT⟩ = H}
  have hadj_in_G : ∀ {q : ↥Tᶜ} {p : {t : V // t ≠ u}}, G'.Adj p q.1 → G.Adj p.1 q.1.1 := by
    intro q p hpq
    rcases (operationDFour_adj.mp hpq) with hG | ⟨_, ⟨_, hqz⟩ | ⟨_, hqx⟩⟩
    · exact hG
    · exact (q.2 (by simp [T, Subtype.ext hqz])).elim
    · exact (q.2 (by simp [T, Subtype.ext hqx])).elim
  have hcomp_ne : ∀ H, (compSet H).Nonempty := fun H ↦ by
    obtain ⟨q, hq⟩ := H.exists_rep
    exact ⟨q.1.1, q.1.2, q.2, hq⟩
  have hcomp_conn : ∀ H, (G.induce (compSet H)).Connected := fun H ↦ by
    obtain ⟨q₀, hq₀⟩ := H.exists_rep
    rw [connected_iff]
    refine ⟨?_, ⟨⟨q₀.1.1, q₀.1.2, q₀.2, hq₀⟩⟩⟩
    rintro ⟨a, ha_u, haT, haH⟩ ⟨b, hb_u, hbT, hbH⟩
    obtain ⟨p⟩ := ConnectedComponent.exact (haH.trans hbH.symm)
    have hwalk : ∀ {r s : ↥Tᶜ} (w : (G'.induce Tᶜ).Walk r s)
        (hrH : (G'.induce Tᶜ).connectedComponentMk r = H)
        (hsH : (G'.induce Tᶜ).connectedComponentMk s = H),
        (G.induce (compSet H)).Reachable ⟨r.1.1, r.1.2, r.2, hrH⟩ ⟨s.1.1, s.1.2, s.2, hsH⟩ := by
      intro r s w
      induction w with
      | nil => intro _ _; exact Reachable.refl _
      | @cons p₁ p₂ p₃ hp₁₂ w' ih =>
        intro hrH hsH
        have hp₂H : (G'.induce Tᶜ).connectedComponentMk p₂ = H :=
          (ConnectedComponent.sound hp₁₂.reachable.symm).trans hrH
        have hstep : (G.induce (compSet H)).Adj
            ⟨p₁.1.1, p₁.1.2, p₁.2, hrH⟩ ⟨p₂.1.1, p₂.1.2, p₂.2, hp₂H⟩ :=
          induce_adj.mpr (hadj_in_G (induce_adj.mp hp₁₂))
        exact hstep.reachable.trans (ih hp₂H hsH)
    exact hwalk p haH hbH
  let L : Fin 3 → Set V
    | ⟨0, _⟩ => {x'.1}
    | ⟨1, _⟩ => {y'.1}
    | ⟨_ + 2, _⟩ => {z'.1}
  let R : Fin 3 → Set V
    | ⟨0, _⟩ => {u}
    | ⟨1, _⟩ => compSet H₁
    | ⟨_ + 2, _⟩ => compSet H₂
  have hsing_conn : ∀ v : V, (G.induce ({v} : Set V)).Connected := fun v ↦ by
    rw [connected_iff]
    exact ⟨fun ⟨_, ha⟩ ⟨_, hb⟩ ↦ by
      rw [Set.mem_singleton_iff] at ha hb; subst ha; subst hb; exact Reachable.refl _,
      ⟨⟨v, rfl⟩⟩⟩
  refine not_k33_branch_sets hpl L R ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> dsimp only [L]
    exacts [⟨x'.1, rfl⟩, ⟨y'.1, rfl⟩, ⟨z'.1, rfl⟩]
  · intro j; fin_cases j <;> dsimp only [R]
    · exact ⟨u, rfl⟩
    · exact hcomp_ne H₁
    · exact hcomp_ne H₂
  · intro i; fin_cases i <;> dsimp only [L] <;> exact hsing_conn _
  · intro j; fin_cases j <;> dsimp only [R]
    · exact hsing_conn u
    · exact hcomp_conn H₁
    · exact hcomp_conn H₂
  · intro i₁ i₂ hne; rw [Set.disjoint_left]; intro v hv1 hv2
    fin_cases i₁ <;> fin_cases i₂ <;>
      (dsimp only [L] at hv1 hv2; rw [Set.mem_singleton_iff] at hv1 hv2)
    all_goals first | exact hne rfl | exact hxy (Subtype.ext (hv1.symm.trans hv2)) |
      exact hxy (Subtype.ext (hv2.symm.trans hv1)) |
      exact hxz (Subtype.ext (hv1.symm.trans hv2)) |
      exact hxz (Subtype.ext (hv2.symm.trans hv1)) |
      exact hyz (Subtype.ext (hv1.symm.trans hv2)) |
      exact hyz (Subtype.ext (hv2.symm.trans hv1))
  · intro j₁ j₂ hne; rw [Set.disjoint_left]; intro v hv1 hv2
    fin_cases j₁ <;> fin_cases j₂ <;> dsimp only [R] at hv1 hv2
    · exact hne rfl
    · rw [Set.mem_singleton_iff] at hv1; exact hv2.1 hv1
    · rw [Set.mem_singleton_iff] at hv1; exact hv2.1 hv1
    · rw [Set.mem_singleton_iff] at hv2; exact hv1.1 hv2
    · exact hne rfl
    · rcases hv1 with ⟨_, _, h1⟩; rcases hv2 with ⟨_, _, h2⟩
      exact hH₂ (h2.symm.trans h1)
    · rw [Set.mem_singleton_iff] at hv2; exact hv1.1 hv2
    · rcases hv1 with ⟨_, _, h1⟩; rcases hv2 with ⟨_, _, h2⟩
      exact hH₂ (h1.symm.trans h2)
    · exact hne rfl
  · intro i j; rw [Set.disjoint_left]; intro v hvL hvR
    fin_cases i <;> fin_cases j <;> dsimp only [L, R] at hvL hvR
    all_goals rw [Set.mem_singleton_iff] at hvL; subst hvL
    · exact x'.2 hvR
    · rcases hvR with ⟨_, hvT, _⟩; exact hvT (by simp [T])
    · rcases hvR with ⟨_, hvT, _⟩; exact hvT (by simp [T])
    · exact y'.2 hvR
    · rcases hvR with ⟨_, hvT, _⟩; exact hvT (by simp [T])
    · rcases hvR with ⟨_, hvT, _⟩; exact hvT (by simp [T])
    · exact z'.2 hvR
    · rcases hvR with ⟨_, hvT, _⟩; exact hvT (by simp [T])
    · rcases hvR with ⟨_, hvT, _⟩; exact hvT (by simp [T])
  · intro i j
    have hobs : ∀ {t' : {t : V // t ≠ u}}, t' ∈ T → ∀ H,
        ∃ v ∈ compSet H, G.Adj t'.1 v := fun ht' H ↦ by
      obtain ⟨q, hqH, hq_adj⟩ := obs1_cut_mem_exists_adj_component h3' (by decide) hT3 hnc H ht'
      exact ⟨q.1.1, ⟨q.1.2, q.2, hqH⟩, hadj_in_G hq_adj⟩
    fin_cases i <;> fin_cases j <;> dsimp only [L, R]
    · exact ⟨x'.1, rfl, u, rfl, hux.symm⟩
    · obtain ⟨v, hv, hadj⟩ := hobs (by simp [T] : x' ∈ T) H₁
      exact ⟨x'.1, rfl, v, hv, hadj⟩
    · obtain ⟨v, hv, hadj⟩ := hobs (by simp [T] : x' ∈ T) H₂
      exact ⟨x'.1, rfl, v, hv, hadj⟩
    · exact ⟨y'.1, rfl, u, rfl, huy.symm⟩
    · obtain ⟨v, hv, hadj⟩ := hobs (by simp [T] : y' ∈ T) H₁
      exact ⟨y'.1, rfl, v, hv, hadj⟩
    · obtain ⟨v, hv, hadj⟩ := hobs (by simp [T] : y' ∈ T) H₂
      exact ⟨y'.1, rfl, v, hv, hadj⟩
    · exact ⟨z'.1, rfl, u, rfl, huz.symm⟩
    · obtain ⟨v, hv, hadj⟩ := hobs (by simp [T] : z' ∈ T) H₁
      exact ⟨z'.1, rfl, v, hv, hadj⟩
    · obtain ⟨v, hv, hadj⟩ := hobs (by simp [T] : z' ∈ T) H₂
      exact ⟨z'.1, rfl, v, hv, hadj⟩

/-- Applying `operationDFour` at a degree-$4$ vertex `u` of a planar triangulation `G` on
`5 ≤ Nat.card V` vertices produces a planar triangulation `G'` in which both facial triangles
`{x', y', z'}` and `{x', w', z'}` sharing the contracted diagonal `x' - z'` are non-separating. -/
theorem degFour_operationDFour_triangulation {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) (hV : 5 ≤ Nat.card V)
    (hedge : G.edgeSet.ncard = 3 * Nat.card V - 6) {u : V} (hdeg : G.degree u = 4) :
    ∃ x' y' z' w' : {t : V // t ≠ u},
      x' ≠ y' ∧ x' ≠ z' ∧ x' ≠ w' ∧ y' ≠ z' ∧ y' ≠ w' ∧ z' ≠ w' ∧
      let G' := operationDFour G u x'.1 z'.1
      G'.IsTopologicallyPlanar ∧
      G'.edgeSet.ncard = 3 * Nat.card {t : V // t ≠ u} - 6 ∧
      (G.IsInducedSubgraphFree (pathGraph 5) → G'.IsInducedSubgraphFree (pathGraph 5)) ∧
      G'.Adj x' z' ∧ G'.Adj x' y' ∧ G'.Adj y' z' ∧ G'.Adj x' w' ∧ G'.Adj w' z' ∧
      (G'.induce ({x', y', z'} : Set {t : V // t ≠ u})ᶜ).Connected ∧
      (G'.induce ({x', w', z'} : Set {t : V // t ≠ u})ᶜ).Connected ∧
      ¬ G.Adj x'.1 z'.1 ∧
      ∀ t : {t : V // t ≠ u}, G.Adj u t.1 ↔ t = x' ∨ t = y' ∨ t = z' ∨ t = w' := by
  classical
  obtain ⟨P, htri⟩ := exists_planarRotation_triangular_of_triangulation hpl (by omega) hedge
  obtain ⟨x, y, z, w, hxy0, hxz0, hxw0, hyz0, hyw0, hzw0, hN, hxy_a, hyz_a, hzw_a, hwx_a, hnxz⟩ :=
    exists_degFour_cycle_missing_diag hpl htri hdeg
  have hux : G.Adj u x := by rw [← mem_neighborSet, hN]; simp
  have huy : G.Adj u y := by rw [← mem_neighborSet, hN]; simp
  have huz : G.Adj u z := by rw [← mem_neighborSet, hN]; simp
  have huw : G.Adj u w := by rw [← mem_neighborSet, hN]; simp
  let x' : {t : V // t ≠ u} := ⟨x, hux.ne.symm⟩
  let y' : {t : V // t ≠ u} := ⟨y, huy.ne.symm⟩
  let z' : {t : V // t ≠ u} := ⟨z, huz.ne.symm⟩
  let w' : {t : V // t ≠ u} := ⟨w, huw.ne.symm⟩
  have hxy : x' ≠ y' := fun h ↦ hxy0 (congrArg Subtype.val h)
  have hxz : x' ≠ z' := fun h ↦ hxz0 (congrArg Subtype.val h)
  have hxw : x' ≠ w' := fun h ↦ hxw0 (congrArg Subtype.val h)
  have hyz : y' ≠ z' := fun h ↦ hyz0 (congrArg Subtype.val h)
  have hyw : y' ≠ w' := fun h ↦ hyw0 (congrArg Subtype.val h)
  have hzw : z' ≠ w' := fun h ↦ hzw0 (congrArg Subtype.val h)
  let G' := operationDFour G u x z
  have hpl' : G'.IsTopologicallyPlanar := isTopologicallyPlanar_operationDFour hpl hN hxy_a hwx_a
  have hcard' : Nat.card {t : V // t ≠ u} = Nat.card V - 1 := operation_natCard_verts u
  have hedge_sum := operationDFour_ncard_edgeSet hN hyw0 hxy_a hwx_a hnxz
  have hedge' : G'.edgeSet.ncard = 3 * Nat.card {t : V // t ≠ u} - 6 := by
    rw [hcard']; change (operationDFour G u x z).edgeSet.ncard = _; omega
  have h3' : G'.IsVertexConnected 3 :=
    isVertexConnected_three_of_ncard_edgeSet_eq hpl' (by omega) hedge'
  refine ⟨x', y', z', w', hxy, hxz, hxw, hyz, hyw, hzw, hpl', hedge',
    fun hf ↦ operationDFour_isInducedSubgraphFree_pathFive hf hN hxy_a hyz_a hzw_a hwx_a,
    operationDFour_adj.mpr (Or.inr ⟨hxz, Or.inl ⟨rfl, rfl⟩⟩),
    operationDFour_adj.mpr (Or.inl hxy_a),
    operationDFour_adj.mpr (Or.inl hyz_a),
    operationDFour_adj.mpr (Or.inl hwx_a.symm),
    operationDFour_adj.mpr (Or.inl hzw_a.symm),
    operationDFour_triangle_nonsep hpl hxy hxz hxw hyz hyw hzw hux huy huz h3',
    operationDFour_triangle_nonsep hpl hxw hxz hxy hzw.symm hyw.symm hyz.symm hux huw huz h3',
    hnxz, ?_⟩
  intro t
  rw [← mem_neighborSet, hN]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.elim (fun hx ↦ Or.inl (Subtype.ext hx)) fun h1 ↦
      h1.elim (fun hy ↦ Or.inr (Or.inl (Subtype.ext hy))) fun h2 ↦
        h2.elim (fun hz ↦ Or.inr (Or.inr (Or.inl (Subtype.ext hz))))
          (fun hw ↦ Or.inr (Or.inr (Or.inr (Subtype.ext hw)))),
    fun h ↦ h.elim (fun hx ↦ Or.inl (congrArg Subtype.val hx)) fun h1 ↦
      h1.elim (fun hy ↦ Or.inr (Or.inl (congrArg Subtype.val hy))) fun h2 ↦
        h2.elim (fun hz ↦ Or.inr (Or.inr (Or.inl (congrArg Subtype.val hz))))
          (fun hw ↦ Or.inr (Or.inr (Or.inr (congrArg Subtype.val hw))))⟩

end NonSeparatingReduction

/-! ### 3. Finite `4 -> 5 -> 6 -> 7 -> 8 -> 9` Tree Verification -/

section FiniteTreeCheck

/-- Converse of `isInducedSubgraphFree_pathFive_of_noPathFiveB`: when `noPathFiveB = false`,
an induced $P_5$ exists in `G`. -/
theorem not_isInducedSubgraphFree_pathFive_of_noPathFiveB_false {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hf : noPathFiveB (fun u v ↦ decide (G.Adj u v)) = false) :
    ¬ G.IsInducedSubgraphFree (pathGraph 5) := by
  let adjB (u v : Fin n) : Bool := decide (G.Adj u v)
  let nbrs (u : Fin n) : List (Fin n) := (List.finRange n).filter fun v ↦ adjB u v
  change (List.finRange n).all _ = false at hf
  obtain ⟨v₀, _, h0⟩ := List.all_eq_false.mp hf
  rw [Bool.not_eq_true] at h0
  obtain ⟨v₁, hv₁, h1⟩ := List.all_eq_false.mp h0
  rw [Bool.not_eq_true] at h1
  obtain ⟨v₂, hv₂, h2⟩ := List.all_eq_false.mp h1
  rw [Bool.not_eq_true] at h2
  obtain ⟨v₃, hv₃, h3⟩ := List.all_eq_false.mp h2
  rw [Bool.not_eq_true, List.isEmpty_eq_false_iff] at h3
  obtain ⟨v₄, hv₄⟩ := List.exists_mem_of_ne_nil _ h3
  dsimp only [nbrs, adjB] at hv₁ hv₂ hv₃ hv₄
  simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, bne_iff_ne] at hv₁ hv₂ hv₃ hv₄
  rcases hv₂ with ⟨hv₁₂, hv₂0_ne, hnv₀₂⟩
  rcases hv₃ with ⟨hv₂₃, ⟨⟨⟨hv₃0_ne, hv₃1_ne⟩, hnv₀₃⟩, hnv₁₃⟩⟩
  rcases hv₄ with ⟨hv₃₄, ⟨⟨⟨⟨⟨hv₄0_ne, hv₄1_ne⟩, hv₄2_ne⟩, hnv₀₄⟩, hnv₁₄⟩, hnv₂₄⟩⟩
  let f : Fin 5 → Fin n
    | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃ | _ => v₄
  have hfinj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp only [f] at hab
    all_goals first | rfl | exact False.elim (hv₁.ne hab) | exact False.elim (hv₁.ne hab.symm) |
      exact False.elim (hv₁₂.ne hab) | exact False.elim (hv₁₂.ne hab.symm) |
      exact False.elim (hv₂₃.ne hab) | exact False.elim (hv₂₃.ne hab.symm) |
      exact False.elim (hv₃₄.ne hab) | exact False.elim (hv₃₄.ne hab.symm) |
      exact False.elim (hv₂0_ne hab.symm) | exact False.elim (hv₂0_ne hab) |
      exact False.elim (hv₃0_ne hab.symm) | exact False.elim (hv₃0_ne hab) |
      exact False.elim (hv₃1_ne hab.symm) | exact False.elim (hv₃1_ne hab) |
      exact False.elim (hv₄0_ne hab.symm) | exact False.elim (hv₄0_ne hab) |
      exact False.elim (hv₄1_ne hab.symm) | exact False.elim (hv₄1_ne hab) |
      exact False.elim (hv₄2_ne hab.symm) | exact False.elim (hv₄2_ne hab)
  intro hfree
  refine hfree ⟨⟨⟨f, hfinj⟩, @fun a b ↦ ?_⟩⟩
  fin_cases a <;> fin_cases b <;> dsimp only [f]
  all_goals first
    | exact iff_of_false (G.loopless.irrefl _) (by decide)
    | exact iff_of_true hv₁ (by decide)
    | exact iff_of_true hv₁.symm (by decide)
    | exact iff_of_true hv₁₂ (by decide)
    | exact iff_of_true hv₁₂.symm (by decide)
    | exact iff_of_true hv₂₃ (by decide)
    | exact iff_of_true hv₂₃.symm (by decide)
    | exact iff_of_true hv₃₄ (by decide)
    | exact iff_of_true hv₃₄.symm (by decide)
    | exact iff_of_false hnv₀₂ (by decide)
    | exact iff_of_false (fun h ↦ hnv₀₂ h.symm) (by decide)
    | exact iff_of_false hnv₀₃ (by decide)
    | exact iff_of_false (fun h ↦ hnv₀₃ h.symm) (by decide)
    | exact iff_of_false hnv₁₃ (by decide)
    | exact iff_of_false (fun h ↦ hnv₁₃ h.symm) (by decide)
    | exact iff_of_false hnv₀₄ (by decide)
    | exact iff_of_false (fun h ↦ hnv₀₄ h.symm) (by decide)
    | exact iff_of_false hnv₁₄ (by decide)
    | exact iff_of_false (fun h ↦ hnv₁₄ h.symm) (by decide)
    | exact iff_of_false hnv₂₄ (by decide)
    | exact iff_of_false (fun h ↦ hnv₂₄ h.symm) (by decide)

/-- Iterative neighborhood growth used as a cut-witness oracle on `Fin n`. -/
@[expose] def compGrow {n : ℕ} (adjB : Fin n → Fin n → Bool) (rem : List (Fin n)) :
    ℕ → List (Fin n) → List (Fin n)
  | 0, A => A
  | k + 1, A =>
    compGrow adjB rem k (rem.filter fun v ↦ decide (v ∈ A) || A.any fun u ↦ adjB u v)

/-- Boolean certificate that `cut = [a, b, c]` disconnects `Fin n` (either `rem` is empty or
`compGrow` exhibits a nonempty proper subset of `rem` with zero cross-edges). -/
@[expose] def hasSepCutB {n : ℕ} (adjB : Fin n → Fin n → Bool) (a b c : Fin n) : Bool :=
  let rem := (List.finRange n).filter fun v ↦ v != a && v != b && v != c
  match rem with
  | [] => true
  | r₀ :: _ =>
    let A := compGrow adjB rem n [r₀]
    decide (r₀ ∈ A) &&
    (rem.any fun v₀ ↦ decide (v₀ ∉ A)) &&
    (A.all fun x ↦ rem.all fun y ↦ decide (y ∈ A) || !adjB x y)

private lemma not_connected_of_hasSepCutB {n : ℕ} (R : SimpleGraph (Fin n)) [DecidableRel R.Adj]
    (a b c : Fin n) (hcut : hasSepCutB (fun u v ↦ decide (R.Adj u v)) a b c = true) :
    ¬ (R.induce ({a, b, c} : Set (Fin n))ᶜ).Connected := by
  dsimp only [hasSepCutB] at hcut
  cases hrem : List.filter (fun v ↦ v != a && v != b && v != c) (List.finRange n) with
  | nil =>
    intro hconn
    obtain ⟨⟨v, hv⟩⟩ := hconn.nonempty
    have hvr : v ∈ List.filter (fun v ↦ v != a && v != b && v != c) (List.finRange n) := by
      simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, bne_iff_ne]
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      tauto
    rw [hrem] at hvr; cases hvr
  | cons r₀ tl =>
    rw [hrem] at hcut
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hcut
    rcases hcut with ⟨⟨hr₀A, ⟨v₀, hv₀_rem, hv₀_notA⟩⟩, hno_cross⟩
    set A := compGrow (fun u v ↦ decide (R.Adj u v)) (r₀ :: tl) n [r₀]
    have hmem_rem : ∀ v : Fin n, v ∈ r₀ :: tl ↔ v ∈ ({a, b, c} : Set (Fin n))ᶜ := fun v ↦ by
      rw [← hrem]
      simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, bne_iff_ne,
        Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    have hr₀_c : r₀ ∈ ({a, b, c} : Set (Fin n))ᶜ := (hmem_rem r₀).mp List.mem_cons_self
    have hv₀_c : v₀ ∈ ({a, b, c} : Set (Fin n))ᶜ := (hmem_rem v₀).mp hv₀_rem
    intro hconn
    obtain ⟨w⟩ := hconn.preconnected ⟨r₀, hr₀_c⟩ ⟨v₀, hv₀_c⟩
    have hstay : ∀ {p q : ↥({a, b, c} : Set (Fin n))ᶜ}
        (p_walk : (R.induce ({a, b, c} : Set (Fin n))ᶜ).Walk p q), p.1 ∈ A → q.1 ∈ A := by
      intro p q p_walk
      induction p_walk with
      | nil => exact id
      | @cons x y z hxy w' ih =>
        intro hxA
        refine ih ?_
        have hy_rem : y.1 ∈ r₀ :: tl := (hmem_rem y.1).mpr y.2
        have hstep := (List.all_eq_true.mp ((List.all_eq_true.mp hno_cross) x.1 hxA)) y.1 hy_rem
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          decide_eq_false_iff_not] at hstep
        exact hstep.resolve_right (not_not.mpr (induce_adj.mp hxy))
    exact hv₀_notA (hstay w hr₀A)

/-- Boolean adjacency of the degree-$3$ extension of `adjB : Fin n → Fin n → Bool` attaching
`Fin.last n` to `{a, b, c}`. -/
@[expose] def extD3AdjB {n : ℕ} (adjB : Fin n → Fin n → Bool) (a b c : Fin n)
    (u v : Fin (n + 1)) : Bool :=
  if hu : u.1 < n then
    if hv : v.1 < n then adjB ⟨u.1, hu⟩ ⟨v.1, hv⟩
    else (⟨u.1, hu⟩ : Fin n) == a || (⟨u.1, hu⟩ : Fin n) == b || (⟨u.1, hu⟩ : Fin n) == c
  else
    if hv : v.1 < n then
      (⟨v.1, hv⟩ : Fin n) == a || (⟨v.1, hv⟩ : Fin n) == b || (⟨v.1, hv⟩ : Fin n) == c
    else false

/-- `SimpleGraph (Fin (n + 1))` attaching `Fin.last n` to `{a, b, c}` in `R`. -/
@[expose] def extD3Graph {n : ℕ} (R : SimpleGraph (Fin n)) [DecidableRel R.Adj]
    (a b c : Fin n) : SimpleGraph (Fin (n + 1)) where
  Adj u v := extD3AdjB (fun x y ↦ decide (R.Adj x y)) a b c u v = true
  symm := ⟨fun u v h ↦ by
    dsimp only [extD3AdjB] at h ⊢
    by_cases hu : u.1 < n <;> by_cases hv : v.1 < n <;>
      simp only [hu, hv, ↓reduceDIte, decide_eq_true_eq] at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun u h ↦ by
    dsimp only [extD3AdjB] at h
    by_cases hu : u.1 < n <;> simp only [hu, ↓reduceDIte, decide_eq_true_eq] at h
    · exact R.loopless.irrefl _ h
    · cases h⟩

instance instDecidableRelExtD3GraphAdj {n : ℕ} (R : SimpleGraph (Fin n)) [DecidableRel R.Adj]
    (a b c : Fin n) : DecidableRel (extD3Graph R a b c).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (extD3AdjB (fun x y ↦ decide (R.Adj x y)) a b c u v = true))

/-- Boolean adjacency of the degree-$4$ extension of `adjB : Fin n → Fin n → Bool` deleting diagonal
`s(x, z)` and attaching `Fin.last n` to `{x, y, z, w}`. -/
@[expose] def extD4AdjB {n : ℕ} (adjB : Fin n → Fin n → Bool) (x z y w : Fin n)
    (u v : Fin (n + 1)) : Bool :=
  if hu : u.1 < n then
    if hv : v.1 < n then
      let u' : Fin n := ⟨u.1, hu⟩
      let v' : Fin n := ⟨v.1, hv⟩
      adjB u' v' && !((u' == x && v' == z) || (u' == z && v' == x))
    else
      let u' : Fin n := ⟨u.1, hu⟩
      u' == x || u' == y || u' == z || u' == w
  else
    if hv : v.1 < n then
      let v' : Fin n := ⟨v.1, hv⟩
      v' == x || v' == y || v' == z || v' == w
    else false

/-- `SimpleGraph (Fin (n + 1))` reversing `operationDFour` along `s(x, z)` and `{y, w}` in `R`. -/
@[expose] def extD4Graph {n : ℕ} (R : SimpleGraph (Fin n)) [DecidableRel R.Adj]
    (x z y w : Fin n) : SimpleGraph (Fin (n + 1)) where
  Adj u v := extD4AdjB (fun p q ↦ decide (R.Adj p q)) x z y w u v = true
  symm := ⟨fun u v h ↦ by
    dsimp only [extD4AdjB] at h ⊢
    by_cases hu : u.1 < n <;> by_cases hv : v.1 < n <;>
      simp only [hu, hv, ↓reduceDIte] at h ⊢
    · simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
        Bool.and_eq_false_eq_eq_false_or_eq_false, decide_eq_true_eq, beq_eq_false_iff_ne] at h ⊢
      refine ⟨h.1.symm, ?_, ?_⟩ <;> tauto
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun u h ↦ by
    dsimp only [extD4AdjB] at h
    by_cases hu : u.1 < n <;> simp only [hu, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at h
    · exact R.loopless.irrefl _ h.1
    · cases h⟩

instance instDecidableRelExtD4GraphAdj {n : ℕ} (R : SimpleGraph (Fin n)) [DecidableRel R.Adj]
    (x z y w : Fin n) : DecidableRel (extD4Graph R x z y w).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (extD4AdjB (fun p q ↦ decide (R.Adj p q)) x z y w u v = true))

/-- Lookup function `Fin m → Fin m` decoded from a `List ℕ` permutation table. -/
@[expose] def permOfList {m : ℕ} (hm : 0 < m) (perm : List ℕ) (u : Fin m) : Fin m :=
  ⟨perm.getD u.1 0 % m, Nat.mod_lt _ hm⟩

/-- Boolean check that `perm : List ℕ` defines a graph isomorphism between `adj₁` and `adj₂` on
`Fin m`. -/
@[expose] def validIsoB {m : ℕ} (hm : 0 < m) (adj₁ adj₂ : Fin m → Fin m → Bool)
    (perm : List ℕ) : Bool :=
  ((List.finRange m).all fun v ↦ (List.finRange m).any fun u ↦ permOfList hm perm u == v) &&
  ((List.finRange m).all fun u ↦ (List.finRange m).all fun v ↦
    adj₁ u v == adj₂ (permOfList hm perm u) (permOfList hm perm v))

private noncomputable def isoOfValidIsoB {m : ℕ} (hm : 0 < m) (G₁ G₂ : SimpleGraph (Fin m))
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {perm : List ℕ}
    (hcert : validIsoB hm (fun u v ↦ decide (G₁.Adj u v))
      (fun u v ↦ decide (G₂.Adj u v)) perm = true) : G₁ ≃g G₂ := by
  simp only [validIsoB, Bool.and_eq_true] at hcert
  rcases hcert with ⟨hsurj_b, hadj_b⟩
  have hsurj : Function.Surjective (permOfList hm perm) := fun v ↦ by
    obtain ⟨u, _, hu⟩ := List.any_eq_true.mp ((List.all_eq_true.mp hsurj_b) v (List.mem_finRange v))
    exact ⟨u, beq_iff_eq.mp hu⟩
  have hbij : Function.Bijective (permOfList hm perm) :=
    ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  refine { toEquiv := Equiv.ofBijective _ hbij, map_rel_iff' := @fun u v ↦ ?_ }
  have h1 := (List.all_eq_true.mp ((List.all_eq_true.mp hadj_b) u (List.mem_finRange u)))
    v (List.mem_finRange v)
  simp only [beq_iff_eq] at h1
  change G₂.Adj (permOfList hm perm u) (permOfList hm perm v) ↔ G₁.Adj u v
  rw [← decide_eq_true_eq (p := G₁.Adj u v), ← decide_eq_true_eq (p := G₂.Adj _ _), h1]

/-- Combined boolean check for a single expansion step `n -> n + 1` from `srcAdj` (`k₁` reps) to
`dstAdj` (`k₂` reps) using explicit isomorphism witnesses `wits`. -/
@[expose] def checkLevelStepB {n k₁ k₂ : ℕ}
    (srcAdj : Fin k₁ → Fin n → Fin n → Bool)
    (dstAdj : Fin k₂ → Fin (n + 1) → Fin (n + 1) → Bool)
    (wits : List (Fin k₂ × List ℕ)) : Bool :=
  let hm : 0 < n + 1 := Nat.succ_pos n
  ((List.finRange k₁).all fun i ↦
    (List.finRange n).all fun a ↦ (List.finRange n).all fun b ↦ (List.finRange n).all fun c ↦
      !(decide (a.1 < b.1 ∧ b.1 < c.1) &&
        srcAdj i a b && srcAdj i a c && srcAdj i b c &&
        !hasSepCutB (srcAdj i) a b c) ||
      !noPathFiveB (extD3AdjB (srcAdj i) a b c) ||
      wits.any fun w ↦ validIsoB hm (extD3AdjB (srcAdj i) a b c) (dstAdj w.1) w.2) &&
  ((List.finRange k₁).all fun i ↦
    (List.finRange n).all fun x ↦ (List.finRange n).all fun z ↦
      (List.finRange n).all fun y ↦ (List.finRange n).all fun w ↦
        !(decide (x.1 < z.1 ∧ y.1 < w.1 ∧ y ≠ x ∧ y ≠ z ∧ w ≠ x ∧ w ≠ z) &&
          srcAdj i x z && srcAdj i x y && srcAdj i y z && srcAdj i x w && srcAdj i w z &&
          !hasSepCutB (srcAdj i) x y z && !hasSepCutB (srcAdj i) x w z) ||
        !noPathFiveB (extD4AdjB (srcAdj i) x z y w) ||
        wits.any fun wt ↦ validIsoB hm (extD4AdjB (srcAdj i) x z y w) (dstAdj wt.1) wt.2)

private lemma exists_lt_triple_eq_set {n : ℕ} {p q r : Fin n}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∃ a b c : Fin n, a.1 < b.1 ∧ b.1 < c.1 ∧ ({a, b, c} : Set (Fin n)) = {p, q, r} := by
  classical
  let S : Finset (Fin n) := {p, q, r}
  have hS3 : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hpq, hpr]), Finset.card_pair hqr]
  let e := S.orderIsoOfFin hS3
  refine ⟨(e 0).1, (e 1).1, (e 2).1, e.strictMono (by decide : (0 : Fin 3) < 1),
    e.strictMono (by decide : (1 : Fin 3) < 2), ?_⟩
  ext t
  have hmem : t ∈ S ↔ t ∈ ({(e 0).1, (e 1).1, (e 2).1} : Set (Fin n)) := by
    constructor
    · intro ht
      obtain ⟨idx, hidx⟩ := e.surjective ⟨t, ht⟩
      have hval : (e idx).1 = t := congrArg Subtype.val hidx
      fin_cases idx <;> simp [← hval]
    · rintro (rfl | rfl | rfl)
      · exact (e 0).2
      · exact (e 1).2
      · exact (e 2).2
  simpa [S] using hmem.symm

private def liftOptionEquiv {V : Type*} [DecidableEq V] {n : ℕ} (u : V)
    (e' : {t : V // t ≠ u} ≃ Fin n) : V ≃ Fin (n + 1) where
  toFun v := if hvu : v = u then Fin.last n else (e' ⟨v, hvu⟩).castSucc
  invFun j := if hj : j.1 < n then (e'.symm ⟨j.1, hj⟩).1 else u
  left_inv v := by
    by_cases hvu : v = u
    · subst hvu; simp
    · simp only [hvu, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt]
      exact congrArg Subtype.val (e'.symm_apply_apply ⟨v, hvu⟩)
  right_inv j := by
    by_cases hj : j.1 < n
    · have hne : (e'.symm ⟨j.1, hj⟩).1 ≠ u := (e'.symm ⟨j.1, hj⟩).2
      simp only [hj, ↓reduceDIte, hne, e'.apply_symm_apply]
      exact Fin.ext rfl
    · simp only [hj, ↓reduceDIte]
      exact Fin.ext (by dsimp only [Fin.last]; have := j.isLt; omega)

private def isoExtD3 {V : Type*} [DecidableEq V] {n : ℕ} {G : SimpleGraph V} {u : V}
    {R : SimpleGraph (Fin n)} [DecidableRel R.Adj]
    (φ : deleteVertGraph G u ≃g R) {a' b' c' : {t : V // t ≠ u}}
    (hu_nbr : ∀ t : {t : V // t ≠ u}, G.Adj u t.1 ↔ t = a' ∨ t = b' ∨ t = c')
    {a b c : Fin n} (hset : ({a, b, c} : Set (Fin n)) = {φ a', φ b', φ c'}) :
    G ≃g extD3Graph R a b c where
  toEquiv := liftOptionEquiv u φ.toEquiv
  map_rel_iff' := @fun v₁ v₂ ↦ by
    have hmem_abc : ∀ t : {t : V // t ≠ u},
        (φ t == a || φ t == b || φ t == c) = true ↔ G.Adj u t.1 := fun t ↦ by
      simp only [Bool.or_eq_true, beq_iff_eq]
      have hm : φ t ∈ ({a, b, c} : Set (Fin n)) ↔ φ t ∈ ({φ a', φ b', φ c'} : Set (Fin n)) :=
        by rw [hset]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, φ.injective.eq_iff] at hm
      exact ⟨fun h ↦ (hu_nbr t).mpr (hm.mp (by tauto)),
        fun h ↦ by have := hm.mpr ((hu_nbr t).mp h); tauto⟩
    change extD3AdjB (fun x y ↦ decide (R.Adj x y)) a b c
      (liftOptionEquiv u φ.toEquiv v₁) (liftOptionEquiv u φ.toEquiv v₂) = true ↔ G.Adj v₁ v₂
    dsimp only [liftOptionEquiv, Equiv.coe_fn_mk, extD3AdjB]
    have hnlt : ¬ (Fin.last n).1 < n := Nat.lt_irrefl n
    by_cases h1 : v₁ = u <;> by_cases h2 : v₂ = u
    · subst h1 h2
      simp only [↓reduceDIte, hnlt, Bool.false_eq_true, false_iff]
      exact G.loopless.irrefl _
    · subst h1
      simp only [↓reduceDIte, h2, hnlt, Fin.val_castSucc, Fin.is_lt, Fin.eta]
      exact hmem_abc ⟨v₂, h2⟩
    · subst h2
      simp only [h1, ↓reduceDIte, hnlt, Fin.val_castSucc, Fin.is_lt, Fin.eta]
      exact (hmem_abc ⟨v₁, h1⟩).trans (G.adj_comm _ _)
    · simp only [h1, h2, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt, Fin.eta, decide_eq_true_eq]
      exact φ.map_rel_iff (a := ⟨v₁, h1⟩) (b := ⟨v₂, h2⟩)

private def isoExtD4 {V : Type*} [DecidableEq V] {n : ℕ} {G : SimpleGraph V} {u : V}
    {x' y' z' w' : {t : V // t ≠ u}} (hx'z' : x' ≠ z') (hnxz : ¬ G.Adj x'.1 z'.1)
    {R : SimpleGraph (Fin n)} [DecidableRel R.Adj]
    (φ : operationDFour G u x'.1 z'.1 ≃g R)
    (hu_nbr : ∀ t : {t : V // t ≠ u}, G.Adj u t.1 ↔ t = x' ∨ t = y' ∨ t = z' ∨ t = w')
    {x z y w : Fin n} (hs_xz : s(x, z) = s(φ x', φ z')) (hs_yw : s(y, w) = s(φ y', φ w')) :
    G ≃g extD4Graph R x z y w where
  toEquiv := liftOptionEquiv u φ.toEquiv
  map_rel_iff' := @fun v₁ v₂ ↦ by
    have hmem_4 : ∀ t : {t : V // t ≠ u},
        (φ t == x || φ t == y || φ t == z || φ t == w) = true ↔ G.Adj u t.1 := fun t ↦ by
      simp only [Bool.or_eq_true, beq_iff_eq]
      have h1 : φ t ∈ s(x, z) ↔ φ t ∈ s(φ x', φ z') := by rw [hs_xz]
      have h2 : φ t ∈ s(y, w) ↔ φ t ∈ s(φ y', φ w') := by rw [hs_yw]
      simp only [Sym2.mem_iff, φ.injective.eq_iff] at h1 h2
      rw [hu_nbr t]
      tauto
    change extD4AdjB (fun p q ↦ decide (R.Adj p q)) x z y w
      (liftOptionEquiv u φ.toEquiv v₁) (liftOptionEquiv u φ.toEquiv v₂) = true ↔ G.Adj v₁ v₂
    dsimp only [liftOptionEquiv, Equiv.coe_fn_mk, extD4AdjB]
    have hnlt : ¬ (Fin.last n).1 < n := Nat.lt_irrefl n
    by_cases h1 : v₁ = u <;> by_cases h2 : v₂ = u
    · subst h1 h2
      simp only [↓reduceDIte, hnlt, Bool.false_eq_true, false_iff]
      exact G.loopless.irrefl _
    · subst h1
      simp only [↓reduceDIte, h2, hnlt, Fin.val_castSucc, Fin.is_lt, Fin.eta]
      exact hmem_4 ⟨v₂, h2⟩
    · subst h2
      simp only [h1, ↓reduceDIte, hnlt, Fin.val_castSucc, Fin.is_lt, Fin.eta]
      exact (hmem_4 ⟨v₁, h1⟩).trans (G.adj_comm _ _)
    · simp only [h1, h2, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt, Fin.eta, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_true_eq]
      let a : {t : V // t ≠ u} := ⟨v₁, h1⟩
      let b : {t : V // t ≠ u} := ⟨v₂, h2⟩
      change R.Adj (φ a) (φ b) ∧
        ((φ a == x && φ b == z) || (φ a == z && φ b == x)) = false ↔ G.Adj v₁ v₂
      rw [φ.map_rel_iff, operationDFour_adj]
      have hp_eq : ((φ a == x && φ b == z) || (φ a == z && φ b == x)) = false ↔
          ¬ (a ≠ b ∧ ((a.1 = x'.1 ∧ b.1 = z'.1) ∨ (a.1 = z'.1 ∧ b.1 = x'.1))) := by
        rw [Bool.eq_false_iff, ne_eq, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true,
          beq_iff_eq, beq_iff_eq, beq_iff_eq, beq_iff_eq, ← Sym2.eq_iff, hs_xz, Sym2.eq_iff,
          φ.injective.eq_iff, φ.injective.eq_iff, φ.injective.eq_iff, φ.injective.eq_iff]
        refine not_congr ⟨fun h ↦ ?_, fun ⟨_, h⟩ ↦ h.imp
          (fun ⟨hax, hbz⟩ ↦ ⟨Subtype.ext hax, Subtype.ext hbz⟩)
          (fun ⟨haz, hbx⟩ ↦ ⟨Subtype.ext haz, Subtype.ext hbx⟩)⟩
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hx'z', Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨hx'z'.symm, Or.inr ⟨rfl, rfl⟩⟩
      rw [hp_eq]
      refine ⟨fun ⟨hor, hnot⟩ ↦ hor.resolve_right hnot, fun hadj ↦ ⟨Or.inl hadj, ?_⟩⟩
      rintro ⟨_, ⟨hax, hbz⟩ | ⟨haz, hbx⟩⟩
      · exact hnxz (hax ▸ hbz ▸ hadj)
      · exact hnxz (haz ▸ hbx ▸ hadj.symm)

private lemma connected_induce_compl_of_iso {U W : Type*} {G₁ : SimpleGraph U}
    {G₂ : SimpleGraph W} (φ : G₁ ≃g G₂) {S₁ : Set U} {S₂ : Set W}
    (hS : ∀ u : U, u ∈ S₁ ↔ φ u ∈ S₂) (hconn : (G₁.induce S₁ᶜ).Connected) :
    (G₂.induce S₂ᶜ).Connected := by
  let iso : G₁.induce S₁ᶜ ≃g G₂.induce S₂ᶜ :=
    { toFun := fun ⟨u, hu⟩ ↦ ⟨φ u, fun h ↦ hu ((hS u).mpr h)⟩
      invFun := fun ⟨w, hw⟩ ↦
        ⟨φ.symm w, fun h ↦ hw (by simpa only [φ.apply_symm_apply] using (hS (φ.symm w)).mp h)⟩
      left_inv := fun ⟨u, _⟩ ↦ Subtype.ext (φ.symm_apply_apply u)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (φ.apply_symm_apply w)
      map_rel_iff' := @fun ⟨u₁, _⟩ ⟨u₂, _⟩ ↦ by
        rw [induce_adj, induce_adj]; exact φ.map_rel_iff }
  obtain ⟨u₀⟩ := hconn.nonempty
  rw [connected_iff]
  refine ⟨fun x y ↦ ?_, ⟨iso u₀⟩⟩
  obtain ⟨p⟩ := hconn.preconnected (iso.symm x) (iso.symm y)
  have hp := p.map iso.toHom
  change (G₂.induce S₂ᶜ).Walk (iso (iso.symm x)) (iso (iso.symm y)) at hp
  rw [iso.apply_symm_apply, iso.apply_symm_apply] at hp
  exact ⟨hp⟩

private lemma exists_lt_pair_eq_sym2 {n : ℕ} {p q : Fin n} (hne : p ≠ q) :
    ∃ a b : Fin n, a.1 < b.1 ∧ s(a, b) = s(p, q) := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact ⟨p, q, hlt, rfl⟩
  · exact ⟨q, p, hgt, Sym2.eq_swap⟩

section LevelStepSound
universe v

/-- Soundness of `checkLevelStepB`: propagates classification of $P_5^{\mathrm{ind}}$-free planar
triangulations from order `n` to order `n + 1` (`4 ≤ n ≤ 8`). -/
theorem level_step_sound {n k₁ k₂ : ℕ} (hn4 : 4 ≤ n) (hn8 : n ≤ 8)
    (src : Fin k₁ → SimpleGraph (Fin n)) [∀ i, DecidableRel (src i).Adj]
    (dst : Fin k₂ → SimpleGraph (Fin (n + 1))) [∀ j, DecidableRel (dst j).Adj]
    (wits : List (Fin k₂ × List ℕ))
    (hsrc : ∀ {W : Type v} [Finite W] (H : SimpleGraph W),
      Nat.card W = n → H.IsTopologicallyPlanar → H.edgeSet.ncard = 3 * n - 6 →
      H.IsInducedSubgraphFree (pathGraph 5) → ∃ i : Fin k₁, Nonempty (H ≃g src i))
    (hstep : checkLevelStepB (fun i u v ↦ decide ((src i).Adj u v))
      (fun j u v ↦ decide ((dst j).Adj u v)) wits = true)
    {V : Type v} [Finite V] (G : SimpleGraph V)
    (hcard : Nat.card V = n + 1) (hpl : G.IsTopologicallyPlanar)
    (hedge : G.edgeSet.ncard = 3 * (n + 1) - 6) (hfree : G.IsInducedSubgraphFree (pathGraph 5)) :
    ∃ j : Fin k₂, Nonempty (G ≃g dst j) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  simp only [checkLevelStepB, Bool.and_eq_true] at hstep
  rcases hstep with ⟨hd3_all, hd4_all⟩
  obtain ⟨u, hu_le4⟩ := triangulation_exists_deg_le_four_of_le_eleven (G := G)
    (by omega) (by omega) (by rw [hcard]; exact hedge)
  have hu_ge3 := triangulation_three_le_degree hpl (by omega) (by rw [hcard]; exact hedge) u
  have hcard' : Nat.card {t : V // t ≠ u} = n := by
    rw [operation_natCard_verts u, hcard]; omega
  rcases (by omega : G.degree u = 3 ∨ G.degree u = 4) with hdeg3 | hdeg4
  · obtain ⟨hpl', hedge', hfree', a', b', c', hab', hac', hbc', ha_b, hb_c, hc_a, hconn', hu_nbr⟩ :=
      degThree_delete_triangulation hpl (by omega) (by rw [hcard]; exact hedge) hdeg3
    rw [hcard'] at hedge'
    obtain ⟨i, ⟨φ⟩⟩ := hsrc (deleteVertGraph G u) hcard' hpl' hedge' (hfree' hfree)
    obtain ⟨a, b, c, hab_lt, hbc_lt, hset⟩ :=
      exists_lt_triple_eq_set (φ.injective.ne hab') (φ.injective.ne hac') (φ.injective.ne hbc')
    have hconn_abc : ((src i).induce ({a, b, c} : Set (Fin n))ᶜ).Connected := by
      refine connected_induce_compl_of_iso φ ?_ hconn'
      intro t
      have hm : φ t ∈ ({a, b, c} : Set (Fin n)) ↔ φ t ∈ ({φ a', φ b', φ c'} : Set (Fin n)) :=
        by rw [hset]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, φ.injective.eq_iff] at hm ⊢
      exact hm.symm
    have hmem_a : a ∈ ({φ a', φ b', φ c'} : Set (Fin n)) := hset ▸ by simp
    have hmem_b : b ∈ ({φ a', φ b', φ c'} : Set (Fin n)) := hset ▸ by simp
    have hmem_c : c ∈ ({φ a', φ b', φ c'} : Set (Fin n)) := hset ▸ by simp
    have htri_src : ∀ {p q : Fin n}, p ∈ ({φ a', φ b', φ c'} : Set (Fin n)) →
        q ∈ ({φ a', φ b', φ c'} : Set (Fin n)) → p ≠ q → (src i).Adj p q := by
      intro p q hp hq hpq
      have ha_b_src : (src i).Adj (φ a') (φ b') := φ.map_rel_iff.mpr ha_b
      have hb_c_src : (src i).Adj (φ b') (φ c') := φ.map_rel_iff.mpr hb_c
      have hc_a_src : (src i).Adj (φ c') (φ a') := φ.map_rel_iff.mpr hc_a
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      all_goals first | exact (hpq rfl).elim | exact ha_b_src | exact ha_b_src.symm |
        exact hb_c_src | exact hb_c_src.symm | exact hc_a_src | exact hc_a_src.symm
    have hs_ab : (src i).Adj a b := htri_src hmem_a hmem_b (Fin.ne_of_lt hab_lt)
    have hs_ac : (src i).Adj a c := htri_src hmem_a hmem_c (Fin.ne_of_lt (lt_trans hab_lt hbc_lt))
    have hs_bc : (src i).Adj b c := htri_src hmem_b hmem_c (Fin.ne_of_lt hbc_lt)
    let ψ : G ≃g extD3Graph (src i) a b c := isoExtD3 φ hu_nbr hset
    have hfree_ext : (extD3Graph (src i) a b c).IsInducedSubgraphFree (pathGraph 5) :=
      (ψ.isInducedSubgraphFree_iff_left (pathGraph 5)).mp hfree
    have hrow := (List.all_eq_true.mp ((List.all_eq_true.mp ((List.all_eq_true.mp
      ((List.all_eq_true.mp hd3_all) i (List.mem_finRange i))) a (List.mem_finRange a)))
      b (List.mem_finRange b))) c (List.mem_finRange c)
    have hguard : (decide (a.1 < b.1 ∧ b.1 < c.1) &&
        decide ((src i).Adj a b) && decide ((src i).Adj a c) && decide ((src i).Adj b c) &&
        !hasSepCutB (fun u v ↦ decide ((src i).Adj u v)) a b c) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
      refine ⟨⟨⟨⟨⟨hab_lt, hbc_lt⟩, hs_ab⟩, hs_ac⟩, hs_bc⟩, ?_⟩
      by_contra hcut
      rw [Bool.not_eq_false] at hcut
      exact not_connected_of_hasSepCutB (src i) a b c hcut hconn_abc
    have hnoP5_true : noPathFiveB (extD3AdjB (fun u v ↦ decide ((src i).Adj u v)) a b c) =
        true := by
      by_contra hfalse
      rw [Bool.not_eq_true] at hfalse
      have hconv : (fun u v ↦ decide ((extD3Graph (src i) a b c).Adj u v)) =
          extD3AdjB (fun u v ↦ decide ((src i).Adj u v)) a b c := by
        funext u v; exact Bool.decide_coe _
      exact not_isInducedSubgraphFree_pathFive_of_noPathFiveB_false (extD3Graph (src i) a b c)
        (hconv ▸ hfalse) hfree_ext
    rw [hguard, hnoP5_true] at hrow
    simp only [Bool.not_true, Bool.false_or, List.any_eq_true] at hrow
    obtain ⟨⟨j, perm⟩, _, hvalid⟩ := hrow
    have hconv : extD3AdjB (fun u v ↦ decide ((src i).Adj u v)) a b c =
        fun u v ↦ decide ((extD3Graph (src i) a b c).Adj u v) := by
      funext u v; exact (Bool.decide_coe _).symm
    rw [hconv] at hvalid
    exact ⟨j, ⟨ψ.trans (isoOfValidIsoB (Nat.succ_pos n) (extD3Graph (src i) a b c) (dst j) hvalid)⟩⟩
  · obtain ⟨x', y', z', w', hxy', hxz', hxw', hyz', hyw', hzw',
      hpl', hedge', hfree', hxz_a, hxy_a, hyz_a, hxw_a, hwz_a,
      hconn_xyz', hconn_xwz', hnxz, hu_nbr⟩ :=
      degFour_operationDFour_triangulation hpl (by omega) (by rw [hcard]; exact hedge) hdeg4
    rw [hcard'] at hedge'
    obtain ⟨i, ⟨φ⟩⟩ := hsrc (operationDFour G u x'.1 z'.1) hcard' hpl' hedge' (hfree' hfree)
    obtain ⟨x, z, hxz_lt, hs_xz⟩ := exists_lt_pair_eq_sym2 (φ.injective.ne hxz')
    obtain ⟨y, w, hyw_lt, hs_yw⟩ := exists_lt_pair_eq_sym2 (φ.injective.ne hyw')
    have hmem_xz : ∀ t, t ∈ s(x, z) ↔ t = φ x' ∨ t = φ z' := fun t ↦ by
      rw [hs_xz, Sym2.mem_iff]
    have hmem_yw : ∀ t, t ∈ s(y, w) ↔ t = φ y' ∨ t = φ w' := fun t ↦ by
      rw [hs_yw, Sym2.mem_iff]
    have hx_or := (hmem_xz x).mp (Sym2.mem_mk_left x z)
    have hz_or := (hmem_xz z).mp (Sym2.mem_mk_right x z)
    have hy_or := (hmem_yw y).mp (Sym2.mem_mk_left y w)
    have hw_or := (hmem_yw w).mp (Sym2.mem_mk_right y w)
    have hy_ne_x : y ≠ x := by
      rcases hy_or with rfl | rfl <;> rcases hx_or with rfl | rfl
      · exact φ.injective.ne hxy'.symm
      · exact φ.injective.ne hyz'
      · exact φ.injective.ne hxw'.symm
      · exact φ.injective.ne hzw'.symm
    have hy_ne_z : y ≠ z := by
      rcases hy_or with rfl | rfl <;> rcases hz_or with rfl | rfl
      · exact φ.injective.ne hxy'.symm
      · exact φ.injective.ne hyz'
      · exact φ.injective.ne hxw'.symm
      · exact φ.injective.ne hzw'.symm
    have hw_ne_x : w ≠ x := by
      rcases hw_or with rfl | rfl <;> rcases hx_or with rfl | rfl
      · exact φ.injective.ne hxy'.symm
      · exact φ.injective.ne hyz'
      · exact φ.injective.ne hxw'.symm
      · exact φ.injective.ne hzw'.symm
    have hw_ne_z : w ≠ z := by
      rcases hw_or with rfl | rfl <;> rcases hz_or with rfl | rfl
      · exact φ.injective.ne hxy'.symm
      · exact φ.injective.ne hyz'
      · exact φ.injective.ne hxw'.symm
      · exact φ.injective.ne hzw'.symm
    have hs_xz_adj : (src i).Adj x z := by
      have ha : (src i).Adj (φ x') (φ z') := φ.map_rel_iff.mpr hxz_a
      rcases Sym2.eq_iff.mp hs_xz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ha
      · exact ha.symm
    have hs_yw_adj : ∀ {q : Fin n}, q = φ y' ∨ q = φ w' → (src i).Adj x q ∧ (src i).Adj q z := by
      intro q hq
      have h1 : (src i).Adj (φ x') (φ y') := φ.map_rel_iff.mpr hxy_a
      have h2 : (src i).Adj (φ y') (φ z') := φ.map_rel_iff.mpr hyz_a
      have h3 : (src i).Adj (φ x') (φ w') := φ.map_rel_iff.mpr hxw_a
      have h4 : (src i).Adj (φ w') (φ z') := φ.map_rel_iff.mpr hwz_a
      rcases Sym2.eq_iff.mp hs_xz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hq with rfl | rfl
      · exact ⟨h1, h2⟩
      · exact ⟨h3, h4⟩
      · exact ⟨h2.symm, h1.symm⟩
      · exact ⟨h4.symm, h3.symm⟩
    have hconn_tri : ∀ {q : Fin n}, q = φ y' ∨ q = φ w' →
        ((src i).induce ({x, q, z} : Set (Fin n))ᶜ).Connected := by
      have hset_iff : ∀ (q' : {t : V // t ≠ u}) (t : {t : V // t ≠ u}),
          t ∈ ({x', q', z'} : Set {t : V // t ≠ u}) ↔ φ t ∈ ({x, φ q', z} : Set (Fin n)) := by
        intro q' t
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        have hm : φ t = x ∨ φ t = z ↔ t = x' ∨ t = z' := by
          simpa only [Sym2.mem_iff, φ.injective.eq_iff] using hmem_xz (φ t)
        rw [φ.injective.eq_iff]
        exact ⟨fun h ↦ by
            rcases h with h1 | rfl | h3
            · exact (hm.mpr (Or.inl h1)).elim Or.inl (Or.inr ∘ Or.inr)
            · exact Or.inr (Or.inl rfl)
            · exact (hm.mpr (Or.inr h3)).elim Or.inl (Or.inr ∘ Or.inr),
          fun h ↦ by
            rcases h with hx | rfl | hz
            · exact (hm.mp (Or.inl hx)).elim Or.inl (Or.inr ∘ Or.inr)
            · exact Or.inr (Or.inl rfl)
            · exact (hm.mp (Or.inr hz)).elim Or.inl (Or.inr ∘ Or.inr)⟩
      intro q hq
      rcases hq with rfl | rfl
      · exact connected_induce_compl_of_iso φ (hset_iff y') hconn_xyz'
      · exact connected_induce_compl_of_iso φ (hset_iff w') hconn_xwz'
    let ψ : G ≃g extD4Graph (src i) x z y w := isoExtD4 hxz' hnxz φ hu_nbr hs_xz hs_yw
    have hfree_ext : (extD4Graph (src i) x z y w).IsInducedSubgraphFree (pathGraph 5) :=
      (ψ.isInducedSubgraphFree_iff_left (pathGraph 5)).mp hfree
    have hrow := (List.all_eq_true.mp ((List.all_eq_true.mp ((List.all_eq_true.mp
      ((List.all_eq_true.mp ((List.all_eq_true.mp hd4_all) i (List.mem_finRange i)))
        x (List.mem_finRange x))) z (List.mem_finRange z)))
        y (List.mem_finRange y))) w (List.mem_finRange w)
    have hncut_y : (!hasSepCutB (fun u v ↦ decide ((src i).Adj u v)) x y z) = true := by
      rw [Bool.not_eq_true']
      by_contra hcut
      rw [Bool.not_eq_false] at hcut
      exact not_connected_of_hasSepCutB (src i) x y z hcut (hconn_tri hy_or)
    have hncut_w : (!hasSepCutB (fun u v ↦ decide ((src i).Adj u v)) x w z) = true := by
      rw [Bool.not_eq_true']
      by_contra hcut
      rw [Bool.not_eq_false] at hcut
      exact not_connected_of_hasSepCutB (src i) x w z hcut (hconn_tri hw_or)
    have hguard : (decide (x.1 < z.1 ∧ y.1 < w.1 ∧ y ≠ x ∧ y ≠ z ∧ w ≠ x ∧ w ≠ z) &&
        decide ((src i).Adj x z) && decide ((src i).Adj x y) && decide ((src i).Adj y z) &&
        decide ((src i).Adj x w) && decide ((src i).Adj w z) &&
        !hasSepCutB (fun u v ↦ decide ((src i).Adj u v)) x y z &&
        !hasSepCutB (fun u v ↦ decide ((src i).Adj u v)) x w z) = true := by
      rw [decide_eq_true ⟨hxz_lt, hyw_lt, hy_ne_x, hy_ne_z, hw_ne_x, hw_ne_z⟩,
        decide_eq_true hs_xz_adj, decide_eq_true (hs_yw_adj hy_or).1,
        decide_eq_true (hs_yw_adj hy_or).2, decide_eq_true (hs_yw_adj hw_or).1,
        decide_eq_true (hs_yw_adj hw_or).2, hncut_y, hncut_w]
      rfl
    have hnoP5_true : noPathFiveB (extD4AdjB (fun u v ↦ decide ((src i).Adj u v)) x z y w) =
        true := by
      by_contra hfalse
      rw [Bool.not_eq_true] at hfalse
      have hconv : (fun u v ↦ decide ((extD4Graph (src i) x z y w).Adj u v)) =
          extD4AdjB (fun u v ↦ decide ((src i).Adj u v)) x z y w := by
        funext u v; exact Bool.decide_coe _
      exact not_isInducedSubgraphFree_pathFive_of_noPathFiveB_false (extD4Graph (src i) x z y w)
        (hconv ▸ hfalse) hfree_ext
    rw [hguard, hnoP5_true] at hrow
    simp only [Bool.not_true, Bool.false_or, List.any_eq_true] at hrow
    obtain ⟨⟨j, perm⟩, _, hvalid⟩ := hrow
    have hconv : extD4AdjB (fun u v ↦ decide ((src i).Adj u v)) x z y w =
        fun u v ↦ decide ((extD4Graph (src i) x z y w).Adj u v) := by
      funext u v; exact (Bool.decide_coe _).symm
    rw [hconv] at hvalid
    exact ⟨j, ⟨ψ.trans
      (isoOfValidIsoB (Nat.succ_pos n) (extD4Graph (src i) x z y w) (dst j) hvalid)⟩⟩

end LevelStepSound

/-! ### 4. Small-Order Representatives (`n = 4, 5, 6, 7`) and `4 -> 5 -> 6 -> 7 -> 8 -> 9` -/

private def dirEdges4_0 : List (Fin 4 × Fin 4) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

private def dirEdges5_0 : List (Fin 5 × Fin 5) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4)]

private def dirEdges6_0 : List (Fin 6 × Fin 6) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (3, 5)]

private def dirEdges6_1 : List (Fin 6 × Fin 6) :=
  [(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (3, 5), (4, 5)]

private def dirEdges7_0 : List (Fin 7 × Fin 7) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5),
   (2, 3), (2, 4), (2, 6), (3, 5), (3, 6)]

private def dirEdges7_1 : List (Fin 7 × Fin 7) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5),
   (2, 3), (2, 4), (2, 6), (3, 5), (4, 6)]

private def dirEdges7_2 : List (Fin 7 × Fin 7) :=
  [(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6),
   (2, 3), (2, 4), (3, 5), (4, 6), (5, 6)]

private def dirEdges7_3 : List (Fin 7 × Fin 7) :=
  [(0, 1), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5),
   (2, 3), (2, 4), (2, 6), (3, 5), (3, 6), (4, 6)]

private def rep4 : Fin 1 → SimpleGraph (Fin 4)
  | _ => graphOfDirEdges dirEdges4_0 (by decide)

private instance instDecidableRelRep4Adj (i : Fin 1) : DecidableRel (rep4 i).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (dirEdgesAdjB dirEdges4_0 u v = true))

private def rep5 : Fin 1 → SimpleGraph (Fin 5)
  | _ => graphOfDirEdges dirEdges5_0 (by decide)

private instance instDecidableRelRep5Adj (i : Fin 1) : DecidableRel (rep5 i).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (dirEdgesAdjB dirEdges5_0 u v = true))

private def rep6 : Fin 2 → SimpleGraph (Fin 6)
  | ⟨0, _⟩ => graphOfDirEdges dirEdges6_0 (by decide)
  | ⟨_ + 1, _⟩ => graphOfDirEdges dirEdges6_1 (by decide)

private instance instDecidableRelRep6Adj : (i : Fin 2) → DecidableRel (rep6 i).Adj
  | ⟨0, _⟩ => fun u v ↦ inferInstanceAs (Decidable (dirEdgesAdjB dirEdges6_0 u v = true))
  | ⟨_ + 1, _⟩ => fun u v ↦ inferInstanceAs (Decidable (dirEdgesAdjB dirEdges6_1 u v = true))

private def rep7 : Fin 4 → SimpleGraph (Fin 7)
  | ⟨0, _⟩ => graphOfDirEdges dirEdges7_0 (by decide)
  | ⟨1, _⟩ => graphOfDirEdges dirEdges7_1 (by decide)
  | ⟨2, _⟩ => graphOfDirEdges dirEdges7_2 (by decide)
  | ⟨_ + 3, _⟩ => graphOfDirEdges dirEdges7_3 (by decide)

private instance instDecidableRelRep7Adj : (i : Fin 4) → DecidableRel (rep7 i).Adj
  | ⟨0, _⟩ => fun u v ↦ inferInstanceAs (Decidable (dirEdgesAdjB dirEdges7_0 u v = true))
  | ⟨1, _⟩ => fun u v ↦ inferInstanceAs (Decidable (dirEdgesAdjB dirEdges7_1 u v = true))
  | ⟨2, _⟩ => fun u v ↦ inferInstanceAs (Decidable (dirEdgesAdjB dirEdges7_2 u v = true))
  | ⟨_ + 3, _⟩ => fun u v ↦ inferInstanceAs (Decidable (dirEdgesAdjB dirEdges7_3 u v = true))

private def wits4To5 : List (Fin 1 × List ℕ) :=
  [(0, [0, 1, 2, 3, 4]), (0, [0, 1, 3, 2, 4]), (0, [0, 3, 1, 2, 4]), (0, [3, 0, 1, 2, 4]),
   (0, [3, 4, 0, 1, 2]), (0, [3, 0, 4, 1, 2]), (0, [3, 0, 1, 4, 2]), (0, [0, 3, 4, 1, 2]),
   (0, [0, 3, 1, 4, 2]), (0, [0, 1, 3, 4, 2])]

private def wits5To6 : List (Fin 2 × List ℕ) :=
  [(0, [0, 1, 2, 3, 4, 5]), (0, [0, 1, 2, 4, 3, 5]), (0, [0, 2, 1, 3, 4, 5]),
   (0, [0, 2, 1, 4, 3, 5]), (0, [2, 0, 1, 3, 4, 5]), (0, [2, 0, 1, 4, 3, 5]),
   (1, [0, 1, 2, 3, 4, 5]), (1, [0, 2, 1, 3, 4, 5]), (0, [2, 0, 1, 5, 4, 3]),
   (0, [2, 0, 1, 4, 5, 3]), (1, [0, 2, 5, 3, 4, 1]), (0, [0, 2, 1, 5, 4, 3]),
   (0, [0, 2, 1, 4, 5, 3]), (0, [0, 1, 2, 5, 4, 3]), (0, [0, 1, 2, 4, 5, 3])]

private def wits6To7 : List (Fin 4 × List ℕ) :=
  [(0, [0, 1, 2, 3, 4, 5, 6]), (1, [0, 1, 2, 3, 4, 5, 6]), (1, [0, 1, 3, 2, 5, 4, 6]),
   (0, [1, 0, 2, 3, 4, 5, 6]), (1, [1, 0, 2, 3, 4, 5, 6]), (1, [1, 0, 3, 2, 5, 4, 6]),
   (3, [0, 2, 1, 3, 4, 6, 5]), (3, [0, 2, 1, 4, 3, 6, 5]), (3, [0, 2, 4, 1, 6, 3, 5]),
   (3, [0, 2, 4, 6, 1, 3, 5]), (3, [2, 0, 1, 3, 4, 6, 5]), (3, [2, 0, 1, 4, 3, 6, 5]),
   (3, [2, 0, 4, 1, 6, 3, 5]), (3, [2, 0, 4, 6, 1, 3, 5]), (2, [0, 1, 2, 3, 4, 5, 6]),
   (3, [0, 1, 2, 3, 4, 5, 6]), (3, [0, 1, 3, 2, 5, 4, 6]), (1, [1, 0, 2, 3, 6, 5, 4]),
   (1, [1, 0, 3, 2, 5, 6, 4]), (3, [0, 1, 6, 3, 4, 5, 2]), (3, [0, 1, 3, 6, 5, 4, 2]),
   (1, [0, 1, 2, 3, 6, 5, 4]), (1, [0, 1, 3, 2, 5, 6, 4]), (2, [2, 5, 6, 0, 1, 3, 4]),
   (2, [2, 5, 0, 6, 3, 1, 4]), (2, [2, 5, 0, 3, 6, 1, 4]), (2, [2, 5, 3, 0, 1, 6, 4]),
   (2, [2, 5, 4, 0, 1, 3, 6]), (2, [2, 5, 0, 4, 3, 1, 6]), (2, [2, 5, 0, 3, 4, 1, 6]),
   (2, [2, 5, 3, 0, 1, 4, 6]), (2, [0, 1, 2, 5, 4, 6, 3]), (2, [0, 1, 2, 3, 6, 5, 4]),
   (2, [0, 1, 2, 3, 4, 6, 5])]

private def wits7To8 : List (Fin 5 × List ℕ) :=
  [(2, [0, 1, 3, 4, 2, 5, 6, 7]), (0, [4, 0, 1, 5, 3, 6, 7, 2]), (0, [4, 0, 5, 1, 6, 3, 7, 2]),
   (0, [4, 5, 0, 1, 6, 7, 3, 2]), (0, [0, 4, 1, 5, 3, 6, 2, 7]), (0, [0, 1, 4, 3, 5, 2, 6, 7]),
   (1, [0, 1, 4, 3, 5, 2, 6, 7]), (1, [0, 4, 1, 5, 3, 6, 2, 7]), (4, [0, 1, 6, 3, 5, 2, 7, 4]),
   (0, [4, 0, 1, 5, 2, 6, 7, 3]), (0, [4, 0, 5, 1, 6, 2, 7, 3]), (0, [4, 5, 0, 1, 6, 7, 2, 3]),
   (1, [0, 1, 4, 3, 5, 7, 6, 2]), (1, [0, 4, 1, 5, 3, 6, 7, 2]), (3, [1, 6, 7, 2, 5, 3, 4, 0]),
   (3, [1, 6, 2, 7, 3, 5, 4, 0]), (3, [1, 6, 2, 3, 7, 4, 5, 0]), (3, [1, 6, 3, 2, 4, 7, 5, 0]),
   (3, [1, 6, 3, 4, 2, 5, 7, 0]), (3, [1, 6, 0, 2, 5, 3, 4, 7]), (3, [1, 6, 2, 0, 3, 5, 4, 7]),
   (3, [1, 6, 2, 3, 0, 4, 5, 7]), (3, [1, 6, 3, 2, 4, 0, 5, 7]), (3, [1, 6, 3, 4, 2, 5, 0, 7]),
   (3, [1, 6, 7, 2, 5, 3, 0, 4]), (3, [1, 2, 7, 6, 0, 3, 5, 4]), (3, [1, 2, 6, 5, 3, 0, 4, 7])]

private lemma base_four_iso_rep4 {W : Type*} [Finite W]
    (H : SimpleGraph W) (hcard : Nat.card W = 4)
    (hedge : H.edgeSet.ncard = 6) : ∃ i : Fin 1, Nonempty (H ≃g rep4 i) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  have hfc : Fintype.card W = 4 := by rwa [← Nat.card_eq_fintype_card]
  let e0 : Fin 4 ≃ W := (Fintype.equivFinOfCardEq hfc).symm
  let H4 : SimpleGraph (Fin 4) :=
    { Adj := fun u v ↦ H.Adj (e0 u) (e0 v)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ H.loopless.irrefl _ h⟩ }
  let instH4 : DecidableRel H4.Adj := fun u v ↦ inferInstanceAs (Decidable (H.Adj (e0 u) (e0 v)))
  let iso0 : H4 ≃g H := { toEquiv := e0, map_rel_iff' := Iff.rfl }
  have hc4 : H4.edgeFinset.card = 6 := by
    rw [← Set.ncard_coe_finset, H4.coe_edgeFinset, ← Nat.card_coe_set_eq,
      Nat.card_congr iso0.mapEdgeSet, Nat.card_coe_set_eq, hedge]
  have hsub : H4.edgeFinset ⊆ (rep4 0).edgeFinset := fun e he ↦ by
    induction e using Sym2.ind with | _ a b =>
    have hne : a ≠ b := H4.ne_of_adj (by rwa [mem_edgeFinset, mem_edgeSet] at he)
    rw [mem_edgeFinset, mem_edgeSet]
    revert hne; fin_cases a <;> fin_cases b <;> decide
  have hcard_r4 : (rep4 0).edgeFinset.card = 6 := by decide
  have heq : H4.edgeFinset = (rep4 0).edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨0, ⟨iso0.symm.trans { toEquiv := Equiv.refl _, map_rel_iff' := @fun a b ↦ ?_ }⟩⟩
  change (rep4 0).Adj a b ↔ H4.Adj a b
  rw [← mem_edgeSet, ← mem_edgeSet, ← mem_edgeFinset, ← mem_edgeFinset, heq]

private lemma step4To5_cert :
    checkLevelStepB (fun i u v ↦ decide ((rep4 i).Adj u v))
      (fun j u v ↦ decide ((rep5 j).Adj u v)) wits4To5 = true := by decide

private lemma step5To6_cert :
    checkLevelStepB (fun i u v ↦ decide ((rep5 i).Adj u v))
      (fun j u v ↦ decide ((rep6 j).Adj u v)) wits5To6 = true := by decide

private lemma step6To7_cert :
    checkLevelStepB (fun i u v ↦ decide ((rep6 i).Adj u v))
      (fun j u v ↦ decide ((rep7 j).Adj u v)) wits6To7 = true := by decide

private lemma step7To8_cert :
    checkLevelStepB (fun i u v ↦ decide ((rep7 i).Adj u v))
      (fun j u v ↦ decide ((fig4Triangulation j).Adj u v)) wits7To8 = true := by decide

private def emptyRep9 : Fin 0 → SimpleGraph (Fin 9) := Fin.elim0

private instance instDecidableRelEmptyRep9Adj (j : Fin 0) : DecidableRel (emptyRep9 j).Adj :=
  Fin.elim0 j

private lemma step8To9_cert :
    checkLevelStepB (fun i u v ↦ decide ((fig4Triangulation i).Adj u v))
      (fun j u v ↦ decide ((emptyRep9 j).Adj u v)) [] = true := by decide

section EightClassification
universe w

/-- **Completeness of `Figure \ref{fig:8trnoP5}` (`main.tex:844-977`)**: every $8$-vertex
topologically planar triangulation (`18` edges) that is $P_5^{\mathrm{ind}}$-free is isomorphic to
`fig4Triangulation i` (`A, C, D, E, F`) for some `i : Fin 5`. -/
theorem exists_iso_fig4Triangulation_of_eight {V : Type w} [Finite V]
    (G : SimpleGraph V) (hcard : Nat.card V = 8)
    (hpl : G.IsTopologicallyPlanar) (hedge : G.edgeSet.ncard = 18)
    (hfree : G.IsInducedSubgraphFree (pathGraph 5)) :
    ∃ i : Fin 5, Nonempty (G ≃g fig4Triangulation i) := by
  have h4 : ∀ {W : Type w} [Finite W] (H : SimpleGraph W),
      Nat.card W = 4 → H.IsTopologicallyPlanar → H.edgeSet.ncard = 3 * 4 - 6 →
      H.IsInducedSubgraphFree (pathGraph 5) → ∃ i : Fin 1, Nonempty (H ≃g rep4 i) :=
    fun H hc _ he _ ↦ base_four_iso_rep4 H hc he
  have h5 := fun {W : Type w} [Finite W] (H : SimpleGraph W) hc hp he hf ↦
    level_step_sound (by decide) (by decide) rep4 rep5 wits4To5 h4 step4To5_cert H hc hp he hf
  have h6 := fun {W : Type w} [Finite W] (H : SimpleGraph W) hc hp he hf ↦
    level_step_sound (by decide) (by decide) rep5 rep6 wits5To6 h5 step5To6_cert H hc hp he hf
  have h7 := fun {W : Type w} [Finite W] (H : SimpleGraph W) hc hp he hf ↦
    level_step_sound (by decide) (by decide) rep6 rep7 wits6To7 h6 step6To7_cert H hc hp he hf
  exact level_step_sound (by decide) (by decide) rep7 fig4Triangulation wits7To8 h7 step7To8_cert
    G hcard hpl hedge hfree

private lemma not_isInducedSubgraphFree_pathFive_of_nine {V : Type w} [Finite V]
    (G : SimpleGraph V) (hcard : Nat.card V = 9)
    (hpl : G.IsTopologicallyPlanar) (hedge : G.edgeSet.ncard = 21) :
    ¬ G.IsInducedSubgraphFree (pathGraph 5) := by
  intro hfree
  have h8 : ∀ {W : Type w} [Finite W] (H : SimpleGraph W),
      Nat.card W = 8 → H.IsTopologicallyPlanar → H.edgeSet.ncard = 3 * 8 - 6 →
      H.IsInducedSubgraphFree (pathGraph 5) → ∃ i : Fin 5, Nonempty (H ≃g fig4Triangulation i) :=
    fun H hc hp he hf ↦ exists_iso_fig4Triangulation_of_eight H hc hp he hf
  obtain ⟨j, _⟩ := level_step_sound (by decide) (by decide) fig4Triangulation emptyRep9 []
    h8 step8To9_cert G hcard hpl hedge hfree
  exact Fin.elim0 j

end EightClassification

end FiniteTreeCheck

/-! ### 5. Lemma 4.2 (`\label{>9tr>indP5}`, `main.tex:977-983`) -/

section LemmaGeNineTriangulation

universe u

/-- **Lemma 4.2 (`\label{>9tr>indP5}`)** (`main.tex:977-983`): every finite topologically planar
triangulation on `9 ≤ Nat.card V` vertices (`G.edgeSet.ncard = 3 * Nat.card V - 6`) contains an
induced $P_5$. -/
theorem triangulation_ge_nine_not_isInducedSubgraphFree_pathFive {V : Type u} [Finite V]
    {G : SimpleGraph V} (hV : 9 ≤ Nat.card V) (hpl : G.IsTopologicallyPlanar)
    (hedge : G.edgeSet.ncard = 3 * Nat.card V - 6) :
    ¬ G.IsInducedSubgraphFree (pathGraph 5) := by
  suffices ∀ (k : ℕ), 9 ≤ k → ∀ {W : Type u} [Finite W] {H : SimpleGraph W},
      Nat.card W = k → H.IsTopologicallyPlanar → H.edgeSet.ncard = 3 * k - 6 →
      ¬ H.IsInducedSubgraphFree (pathGraph 5) from
    this (Nat.card V) hV rfl hpl hedge
  intro k hk9
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro W _ H hcard hHpl hHedge hHfree
    classical
    let _ : Fintype W := Fintype.ofFinite W
    by_cases hk_eq9 : k = 9
    · subst hk_eq9
      exact not_isInducedSubgraphFree_pathFive_of_nine H hcard hHpl hHedge hHfree
    · have hk10 : 10 ≤ k := by omega
      obtain ⟨u, hu_le5⟩ := triangulation_exists_deg_le_five (G := H)
        (by omega) (by rw [hcard]; exact hHedge)
      have hu_ge3 := triangulation_three_le_degree hHpl (by omega) (by rw [hcard]; exact hHedge) u
      have hcard' : Nat.card {t : W // t ≠ u} = k - 1 := by
        rw [operation_natCard_verts u, hcard]
      rcases (by omega : H.degree u = 3 ∨ H.degree u = 4 ∨ H.degree u = 5) with hd3 | hd4 | hd5
      · obtain ⟨hpl', hedge', hfree', _⟩ :=
          degThree_delete_triangulation hHpl (by omega) (by rw [hcard]; exact hHedge) hd3
        rw [hcard'] at hedge'
        exact ih (k - 1) (by omega) (by omega) hcard' hpl' hedge' (hfree' hHfree)
      · obtain ⟨x', y', z', w', _, _, _, _, _, _, hpl', hedge', hfree', _⟩ :=
          degFour_operationDFour_triangulation hHpl (by omega) (by rw [hcard]; exact hHedge) hd4
        rw [hcard'] at hedge'
        exact ih (k - 1) (by omega) (by omega) hcard' hpl' hedge' (hfree' hHfree)
      · obtain ⟨P, htri⟩ := exists_planarRotation_triangular_of_triangulation hHpl
          (by omega) (by rw [hcard]; exact hHedge)
        obtain ⟨x, y, z, w, v, _, _, _, _, _, _, hyv, _, _, _,
          hN, hxy_a, hyz_a, hzw_a, hwv_a, hvx_a, hnxz, hnxw⟩ :=
          exists_degFive_cycle_missing_diags hHpl htri hd5
        have hpl' : (operationDFive H u x z w).IsTopologicallyPlanar :=
          isTopologicallyPlanar_operationDFive hHpl hN hxy_a hvx_a
        have hedge_sum := operationDFive_ncard_edgeSet hN hyv hxy_a hvx_a hnxz hnxw
        have hedge' : (operationDFive H u x z w).edgeSet.ncard = 3 * (k - 1) - 6 := by omega
        have hfree' : (operationDFive H u x z w).IsInducedSubgraphFree (pathGraph 5) :=
          operationDFive_isInducedSubgraphFree_pathFive hHfree hN hxy_a hyz_a hzw_a hwv_a hvx_a
        exact ih (k - 1) (by omega) (by omega) hcard' hpl' hedge' hfree'

/-- Immediate edge-bound consequence of `Lemma \ref{>9tr>indP5}`: any finite
$P_5^{\mathrm{ind}}$-free topologically planar graph on `9 ≤ Nat.card V` vertices has at most
`3 * Nat.card V - 7` edges. -/
theorem ncard_edgeSet_le_three_mul_sub_seven_of_ge_nine {V : Type*} [Finite V]
    {G : SimpleGraph V} (hV : 9 ≤ Nat.card V) (hpl : G.IsTopologicallyPlanar)
    (hfree : G.IsInducedSubgraphFree (pathGraph 5)) :
    G.edgeSet.ncard ≤ 3 * Nat.card V - 7 := by
  have hle : G.edgeSet.ncard ≤ 3 * Nat.card V - 6 :=
    (ncard_edgeSet_le_inducedPlanarExtremalNumber hpl hfree).trans
      (inducedPlanarExtremalNumber_le_three_mul_sub_six (by omega) (pathGraph 5))
  by_contra hgt
  have heq : G.edgeSet.ncard = 3 * Nat.card V - 6 := by omega
  exact triangulation_ge_nine_not_isInducedSubgraphFree_pathFive hV hpl heq hfree

end LemmaGeNineTriangulation

end Papers.arxiv_2604_25829
