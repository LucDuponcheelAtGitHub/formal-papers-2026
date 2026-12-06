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
public import Papers.arxiv_2604_25829.Triangulations
public import Papers.arxiv_2604_25829.BarK2Cycle
public import PaperLib.Combinatorics.PlanarExtremal.Outerplanar

import PaperLib.Combinatorics.ErdosHajnal.Basic
import PaperLib.Combinatorics.StructuralDecomposition.Cograph
import PaperLib.Combinatorics.StructuralDecomposition.EulerFormula
import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski
import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Induced Planar Turán Number of $P_4$: Small Orders, $H_{n,4}$, and $n = 7$

Formalizes the lower-bound constructions and small-order cases of **Theorem `\ref{P_4}`** from
`main.tex` (`main.tex:303-310, 602-613`):
* `inducedPlanarExtremalNumber_pathFour_of_le_six`: for `3 ≤ n ≤ 6`, $K_2 + P_{n-2}$ (`n = 3, 4, 5`)
  and $\overline{K}_2 + C_4$ (`n = 6`) are $P_4^{\mathrm{ind}}$-free planar triangulations, giving
  $\mathrm{ex}_{\mathcal{P}}(n, P_4^{\mathrm{ind}}) = 3n - 6$.
* `le_inducedPlanarExtremalNumber_pathFour`: for `2 ≤ n`, $H_{n,4} = (a P_3 \sqcup P_b) + K_2$
  (`pathFourExtremalGraph n`, `n - 2 = 3 * a + b`, `b < 3`) is topologically planar (as a spanning
  subgraph of $K_2 + P_{n-2}$), $P_4^{\mathrm{ind}}$-free, and has `8 * (n - 2) / 3 + 1` edges.
* `triangulation_seven_not_isInducedSubgraphFree_pathFour`,
  `ncard_edgeSet_pathFour_free_le_seven`, `inducedPlanarExtremalNumber_pathFour_seven`: every
  7-vertex planar triangulation (`15` edges, `main.tex:613`, `Figure \ref{fig:7trhasP4}`) contains
  an induced $P_4$, yielding $\mathrm{ex}_{\mathcal{P}}(7, P_4^{\mathrm{ind}}) = 14$.

## Source correspondence

Corresponds to `main.tex` (arXiv:2604.25829):
* Lines 303–310 (`Theorem \ref{P_4}`), 602–605: small orders `3 ≤ n ≤ 6` and $H_{n,4}$ lower bound.
* Line 613 (`Figure \ref{fig:7trhasP4}`): `n = 7` triangulation obstruction.

## Formalization notes

None.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2604_25829

section Helpers

/-- Characterization of `P_4^{\mathrm{ind}}`-freeness via nonexistence of four vertices
forming an induced path `a - b - c - d`. -/
theorem isInducedSubgraphFree_pathFour_iff {V : Type*} {G : SimpleGraph V} :
    G.IsInducedSubgraphFree (pathGraph 4) ↔
      ∀ a b c d : V, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧
        ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d) :=
  (isCograph_iff_isInducedSubgraphFree G).symm.trans isCograph_iff_forall_four

/-- Cardinality of `G.neighborSet v` equals `G.degree v`. -/
theorem ncard_neighborSet_eq_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (v : V) : (G.neighborSet v).ncard = G.degree v := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]

/-- Deleting one vertex `v` from a finite simple graph removes `(G.neighborSet v).ncard` edges. -/
theorem ncard_edgeSet_eq_ncard_induce_compl_add_ncard {V : Type*} [Finite V]
    (G : SimpleGraph V) (v : V) :
    G.edgeSet.ncard = (G.induce ({v}ᶜ : Set V)).edgeSet.ncard + (G.neighborSet v).ncard := by
  classical
  let _ := Fintype.ofFinite V
  rw [ncard_neighborSet_eq_degree]
  have hpart : G.edgeFinset.card =
      (G.edgeFinset.filter fun e ↦ v ∈ e).card + (G.edgeFinset.filter fun e ↦ v ∉ e).card :=
    (Finset.card_filter_add_card_filter_not (s := G.edgeFinset) (p := fun e ↦ v ∈ e)).symm
  have h1 : (G.edgeFinset.filter fun e ↦ v ∉ e).card =
      (G.induce ({v}ᶜ : Set V)).edgeFinset.card := by
    refine (Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) ?_
      (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h) ?_).symm
    · intro e he; induction e using Sym2.ind with | _ a b =>
      rw [mem_edgeFinset, mem_edgeSet, induce_adj] at he
      refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr he, fun hm ↦ ?_⟩
      simp only [Sym2.map_mk, Sym2.mem_iff] at hm
      rcases hm with h | h <;> [exact a.2 h.symm; exact b.2 h.symm]
    · intro e he; induction e using Sym2.ind with | _ a b =>
      obtain ⟨heG, hv⟩ := Finset.mem_filter.mp he; rw [mem_edgeFinset] at heG
      simp only [Sym2.mem_iff, not_or] at hv
      exact ⟨s(⟨a, fun h ↦ hv.1 h.symm⟩, ⟨b, fun h ↦ hv.2 h.symm⟩), mem_edgeFinset.mpr heG, rfl⟩
  have h2 : (G.edgeFinset.filter fun e ↦ v ∈ e).card = G.degree v := by
    rw [← card_neighborFinset_eq_degree]
    refine (Finset.card_bij (fun w _ ↦ s(v, w)) ?_ ?_ ?_).symm
    · intro w hw; rw [mem_neighborFinset] at hw
      exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hw, by simp⟩
    · intro _ _ _ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, h2⟩ <;> [exact h; exact h2.trans h1]
    · intro e he; induction e using Sym2.ind with | _ a b =>
      obtain ⟨heG, hv⟩ := Finset.mem_filter.mp he; rw [mem_edgeFinset] at heG
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact ⟨b, by rw [mem_neighborFinset]; exact heG, rfl⟩
      · exact ⟨a, by rw [mem_neighborFinset]; exact heG.symm, Sym2.eq_swap⟩
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset,
    ← (G.induce ({v}ᶜ : Set V)).coe_edgeFinset, Set.ncard_coe_finset]
  omega

/-- Edge-set cardinality splits additively across a vertex partition with no cross-edges. -/
theorem ncard_edgeSet_eq_ncard_induce_add_of_no_cross {V : Type*} [Finite V]
    {G : SimpleGraph V} (A : Set V) (hno : ∀ ⦃u v : V⦄, u ∈ A → v ∉ A → ¬ G.Adj u v) :
    G.edgeSet.ncard = (G.induce A).edgeSet.ncard + (G.induce Aᶜ).edgeSet.ncard := by
  classical
  let _ := Fintype.ofFinite V
  let iso := G.induceComplSumIso A hno
  have heq : G.edgeSet.ncard = ((G.induce A) ⊕g (G.induce Aᶜ)).edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact Nat.card_congr iso.symm.mapEdgeSet
  rw [heq, ← ((G.induce A) ⊕g (G.induce Aᶜ)).coe_edgeFinset, Set.ncard_coe_finset,
    card_edgeFinset_sum, ← (G.induce A).coe_edgeFinset, Set.ncard_coe_finset,
    ← (G.induce Aᶜ).coe_edgeFinset, Set.ncard_coe_finset]

/-- Edge-set cardinality splits across a complete join partition. -/
theorem ncard_edgeSet_eq_ncard_induce_add_of_all_cross {V : Type*} [Finite V]
    {G : SimpleGraph V} (A : Set V) (hall : ∀ ⦃u v : V⦄, u ∈ A → v ∉ A → G.Adj u v) :
    G.edgeSet.ncard =
      (G.induce A).edgeSet.ncard + (G.induce Aᶜ).edgeSet.ncard + A.ncard * Aᶜ.ncard := by
  classical
  let _ := Fintype.ofFinite V
  let iso := G.induceComplJoinIso A hall
  have heq : G.edgeSet.ncard = ((G.induce A).join (G.induce Aᶜ)).edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact Nat.card_congr iso.symm.mapEdgeSet
  rw [heq, ← ((G.induce A).join (G.induce Aᶜ)).coe_edgeFinset, Set.ncard_coe_finset,
    card_edgeFinset_join, ← (G.induce A).coe_edgeFinset, Set.ncard_coe_finset,
    ← (G.induce Aᶜ).coe_edgeFinset, Set.ncard_coe_finset, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

private lemma copy_completeBipartiteGraph_of_join {V : Type*} [Finite V] {G : SimpleGraph V}
    {a b : ℕ} {A B : Set V} (hA : a ≤ A.ncard) (hB : b ≤ B.ncard)
    (hdisj : Disjoint A B) (hall : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y) :
    Nonempty (Copy (completeBipartiteGraph (Fin a) (Fin b)) G) := by
  classical
  let _ := Fintype.ofFinite A; let _ := Fintype.ofFinite B
  let eA := Fintype.equivFin A; let eB := Fintype.equivFin B
  have hcA : a ≤ Fintype.card A := by rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hcB : b ≤ Fintype.card B := by rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  refine ⟨⟨⟨Sum.elim
    (fun i ↦ (eA.symm (Fin.castLE hcA i)).1) (fun j ↦ (eB.symm (Fin.castLE hcB j)).1), ?_⟩, ?_⟩⟩
  · rintro (i | i) (j | j) h
    · simp [completeBipartiteGraph] at h
    · exact hall _ (eA.symm _).2 _ (eB.symm _).2
    · exact (hall _ (eA.symm _).2 _ (eB.symm _).2).symm
    · simp [completeBipartiteGraph] at h
  · rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (Fin.castLE_injective hcA (eA.symm.injective (Subtype.ext h)))
    · exact (hdisj.ne_of_mem (eA.symm _).2 (eB.symm _).2 h).elim
    · exact (hdisj.ne_of_mem (eA.symm _).2 (eB.symm _).2 h.symm).elim
    · exact congrArg Sum.inr (Fin.castLE_injective hcB (eB.symm.injective (Subtype.ext h)))

/-- $K_{2,3}$ set-pair obstruction for outerplanar graphs. -/
theorem not_k23_of_join {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsOuterplanar) {A B : Set V} (hA : 2 ≤ A.ncard) (hB : 3 ≤ B.ncard)
    (hdisj : Disjoint A B) (hall : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) : False :=
  let ⟨f⟩ := copy_completeBipartiteGraph_of_join hA hB hdisj hall
  hG.free_completeBipartiteGraph_fin2_fin3 ⟨f⟩

/-- $K_{3,3}$ set-pair obstruction for topologically planar graphs. -/
theorem not_k33_of_join {V : Type*} [Finite V] {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) {A B : Set V} (hA : 3 ≤ A.ncard) (hB : 3 ≤ B.ncard)
    (hdisj : Disjoint A B) (hall : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) : False :=
  let ⟨f⟩ := copy_completeBipartiteGraph_of_join hA hB hdisj hall
  hpl.not_isMinor_completeBipartiteGraph_fin3
    (IsMinor.of_injective_of_adj f.injective (fun _ _ h ↦ f.toHom.map_adj h))

/-- Euler bound for an induced subgraph on a subset `s` of size at least `3`. -/
theorem ncard_edgeSet_induce_le_three_mul_sub_six {V : Type*} [Finite V] {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) {s : Set V} (hs : 3 ≤ s.ncard) :
    (G.induce s).edgeSet.ncard ≤ 3 * s.ncard - 6 := by
  have hEuler := (hpl.induce s).euler_edge_bounds.1 (by rwa [Nat.card_coe_set_eq])
  rw [Nat.card_coe_set_eq] at hEuler; omega

/-- Every disconnected graph on a nonempty vertex type has a nontrivial vertex cut. -/
theorem exists_cut_of_not_connected {V : Type*} [Nonempty V] {G : SimpleGraph V}
    (hnc : ¬ G.Connected) :
    ∃ A : Set V, A.Nonempty ∧ Aᶜ.Nonempty ∧ ∀ ⦃u v : V⦄, u ∈ A → v ∈ Aᶜ → ¬ G.Adj u v := by
  obtain ⟨x₀⟩ := ‹Nonempty V›
  refine ⟨(G.connectedComponentMk x₀).supp, ⟨x₀, rfl⟩, ?_, fun u v hu hv hadj ↦ ?_⟩
  · by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
    refine hnc ⟨fun u v ↦ ConnectedComponent.exact ?_⟩
    have hu : u ∈ (G.connectedComponentMk x₀).supp := h ▸ Set.mem_univ u
    have hv : v ∈ (G.connectedComponentMk x₀).supp := h ▸ Set.mem_univ v
    exact hu.trans hv.symm
  · exact hv ((ConnectedComponent.sound (Adj.reachable hadj)).symm.trans hu)

/-- Every disconnected finite graph with minimum neighbor count `d` splits into parts of size
at least `d + 1`. -/
theorem exists_cut_of_min_neighborSet {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hnc : ¬ G.Connected) {d : ℕ} (hdeg : ∀ x : V, d ≤ (G.neighborSet x).ncard) :
    ∃ A : Set V, d + 1 ≤ A.ncard ∧ d + 1 ≤ Aᶜ.ncard ∧
      ∀ ⦃u v : V⦄, u ∈ A → v ∈ Aᶜ → ¬ G.Adj u v := by
  obtain ⟨A, ⟨a, ha⟩, ⟨b, hb⟩, hno⟩ := exists_cut_of_not_connected hnc
  have hside : ∀ {S : Set V} {x : V}, x ∈ S → (∀ y, G.Adj x y → y ∈ S) → d + 1 ≤ S.ncard :=
    fun {S x} hx hcl ↦ by
      have hc := Set.ncard_le_ncard (show insert x (G.neighborSet x) ⊆ S from fun y hy ↦ by
        rcases hy with rfl | hy
        · exact hx
        · exact hcl y hy) (Set.toFinite _)
      rw [Set.ncard_insert_of_notMem (by simp)] at hc
      exact (Nat.add_le_add_right (hdeg x) 1).trans hc
  exact ⟨A, hside ha (fun y hy ↦ by by_contra hyA; exact hno ha hyA hy),
    hside hb (fun y hy hyA ↦ hno hyA hb hy.symm), hno⟩

/-- Every graph whose complement is disconnected admits a nontrivial join partition. -/
theorem exists_join_of_not_connected_compl {V : Type*} [Nonempty V] {G : SimpleGraph V}
    (hnc : ¬ Gᶜ.Connected) :
    ∃ A : Set V, A.Nonempty ∧ Aᶜ.Nonempty ∧ ∀ ⦃u v : V⦄, u ∈ A → v ∈ Aᶜ → G.Adj u v := by
  obtain ⟨A, hA, hAc, hno⟩ := exists_cut_of_not_connected hnc
  refine ⟨A, hA, hAc, fun u v hu hv ↦ ?_⟩
  by_contra hnad; exact hno hu hv ⟨fun h ↦ hv (h ▸ hu), hnad⟩

/-- Upper bound `G.edgeSet.ncard ≤ (Nat.card V).choose 2` for finite graphs. -/
theorem ncard_edgeSet_le_choose_two {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.edgeSet.ncard ≤ (Nat.card V).choose 2 := by
  classical
  let _ := Fintype.ofFinite V
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card,
    ← card_edgeFinset_top_eq_card_choose_two]
  refine Finset.card_le_card fun e he ↦ ?_
  induction e using Sym2.ind with | _ a b => exact mem_edgeFinset.mpr (mem_edgeFinset.mp he).ne

/-- Sum of neighbor-set cardinalities equals twice the number of edges. -/
theorem sum_ncard_neighborSet_eq_two_mul_ncard_edgeSet {V : Type*} [Fintype V]
    (G : SimpleGraph V) : ∑ v : V, (G.neighborSet v).ncard = 2 * G.edgeSet.ncard := by
  classical
  simp_rw [ncard_neighborSet_eq_degree]
  rw [G.sum_degrees_eq_twice_card_edges, ← G.coe_edgeFinset, Set.ncard_coe_finset]

/-- If `c ≤ f x` for all `x` and `∑ x, f x = Fintype.card α * c`, then `f x = c` everywhere. -/
theorem forall_eq_of_le_of_sum_eq {α : Type*} [Fintype α] {f : α → ℕ} {c : ℕ}
    (hle : ∀ x, c ≤ f x) (hsum : ∑ x : α, f x = Fintype.card α * c) (x : α) : f x = c :=
  ((Finset.sum_eq_sum_iff_of_le (fun y _ ↦ hle y)).mp
    (by simpa [Finset.sum_const, Finset.card_univ] using hsum.symm) x (Finset.mem_univ x)).symm

/-- If `f x ≤ c` for all `x` and `∑ x, f x = Fintype.card α * c`, then `f x = c` everywhere. -/
theorem forall_eq_of_ge_of_sum_eq {α : Type*} [Fintype α] {f : α → ℕ} {c : ℕ}
    (hge : ∀ x, f x ≤ c) (hsum : ∑ x : α, f x = Fintype.card α * c) (x : α) : f x = c :=
  (Finset.sum_eq_sum_iff_of_le (fun y _ ↦ hge y)).mp
    (by simpa [Finset.sum_const, Finset.card_univ] using hsum) x (Finset.mem_univ x)

end Helpers

/-! ### 1. Small Orders `3 ≤ n ≤ 6` and Extremal Family $H_{n,4}$ (`main.tex:602-608`) -/

section LowerBounds

theorem isInducedSubgraphFree_pathFour_joinK2Path_of_le_three {m : ℕ} (hm : m ≤ 3) :
    (joinK2Path m).IsInducedSubgraphFree (pathGraph 4) := by
  rw [← isCograph_iff_isInducedSubgraphFree, joinK2Path_def]
  exact isCograph_top.join (isCograph_of_ncard_le_three (by simp; omega))

theorem isInducedSubgraphFree_pathFour_joinBarK2Cycle_four :
    (joinBarK2Cycle 4).IsInducedSubgraphFree (pathGraph 4) := by
  rw [← isCograph_iff_isInducedSubgraphFree, joinBarK2Cycle_def]
  exact isCograph_bot.join isCograph_cycleGraph_four

/-- Exact value for `3 ≤ n ≤ 6` (`Theorem \ref{P_4}`, `main.tex:307, 602-603`):
$\mathrm{ex}_{\mathcal{P}}(n, P_4^{\mathrm{ind}}) = 3n - 6$. -/
theorem inducedPlanarExtremalNumber_pathFour_of_le_six {n : ℕ} (hn3 : 3 ≤ n) (hn6 : n ≤ 6) :
    inducedPlanarExtremalNumber n (pathGraph 4) = 3 * n - 6 := by
  refine le_antisymm (inducedPlanarExtremalNumber_le_three_mul_sub_six hn3 _) ?_
  by_cases hn5 : n ≤ 5
  · refine le_inducedPlanarExtremalNumber_of_exists (V := Fin 2 ⊕ Fin (n - 2))
      (by simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]; omega)
      (isTopologicallyPlanar_joinK2Path (n - 2))
      (isInducedSubgraphFree_pathFour_joinK2Path_of_le_three (by omega)) ?_
    have h := joinK2Path_ncard_edgeSet (m := n - 2) (by omega)
    have hn2 : n - 2 + 2 = n := by omega
    rw [hn2] at h; exact h.ge
  · have hn_eq : n = 6 := by omega
    subst hn_eq
    refine le_inducedPlanarExtremalNumber_of_exists (V := Fin 2 ⊕ Fin 4)
      (by simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin])
      (isTopologicallyPlanar_joinBarK2Cycle (by decide : 3 ≤ 4))
      isInducedSubgraphFree_pathFour_joinBarK2Cycle_four ?_
    rw [joinBarK2Cycle_ncard_edgeSet (by decide : 3 ≤ 4)]

theorem pathFourExtremalGraph_natCard {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (Fin 2 ⊕ ((Fin ((n - 2) / 3) × Fin 3) ⊕ Fin ((n - 2) % 3))) = n := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

private lemma card_edgeFinset_disjointPathThree (a : ℕ) :
    (SimpleGraph.fromRel (fun x y : Fin a × Fin 3 ↦
      x.1 = y.1 ∧ (pathGraph 3).Adj x.2 y.2)).edgeFinset.card = 2 * a := by
  classical
  let A : SimpleGraph (Fin a × Fin 3) :=
    SimpleGraph.fromRel (fun x y : Fin a × Fin 3 ↦ x.1 = y.1 ∧ (pathGraph 3).Adj x.2 y.2)
  have hdeg : ∀ i j, A.degree (i, j) = (pathGraph 3).degree j := fun i j ↦ by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Eq.symm ((Finset.card_image_of_injective ((pathGraph 3).neighborFinset j)
      (Prod.mk_right_injective i)).symm.trans (congrArg Finset.card ?_))
    ext ⟨i', j'⟩
    simp only [Finset.mem_image, mem_neighborFinset, A, SimpleGraph.fromRel_adj, Prod.mk.injEq,
      ne_eq]
    constructor
    · rintro ⟨k, hk, rfl, rfl⟩
      exact ⟨fun h ↦ hk.ne h.2, Or.inl ⟨rfl, hk⟩⟩
    · rintro ⟨_, ⟨rfl, h⟩ | ⟨hi, h⟩⟩
      · exact ⟨j', h, rfl, rfl⟩
      · exact ⟨j', h.symm, hi.symm, rfl⟩
  have hsum := A.sum_degrees_eq_twice_card_edges
  have hsum3 : ∑ j : Fin 3, (pathGraph 3).degree j = 4 := by decide
  calc A.edgeFinset.card = (∑ p : Fin a × Fin 3, A.degree p) / 2 := by omega
    _ = (∑ i : Fin a, ∑ j : Fin 3, (pathGraph 3).degree j) / 2 := by
        rw [Fintype.sum_prod_type]; simp_rw [hdeg]
    _ = 2 * a := by simp [hsum3]; omega

theorem pathFourExtremalGraph_ncard_edgeSet (n : ℕ) :
    (pathFourExtremalGraph n).edgeSet.ncard = 8 * (n - 2) / 3 + 1 := by
  classical
  let a := (n - 2) / 3
  let b := (n - 2) % 3
  let A : SimpleGraph (Fin a × Fin 3) :=
    SimpleGraph.fromRel (fun x y : Fin a × Fin 3 ↦ x.1 = y.1 ∧ (pathGraph 3).Adj x.2 y.2)
  have hdef : (pathFourExtremalGraph n).edgeSet.ncard =
      ((⊤ : SimpleGraph (Fin 2)).join (A ⊕g pathGraph b)).edgeSet.ncard := by
    rw [pathFourExtremalGraph_def]
  rw [hdef, ← ((⊤ : SimpleGraph (Fin 2)).join (A ⊕g pathGraph b)).coe_edgeFinset,
    Set.ncard_coe_finset, card_edgeFinset_join, card_edgeFinset_sum,
    (by decide : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1),
    card_edgeFinset_disjointPathThree a]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hdiv : 3 * a + b = n - 2 := by dsimp [a, b]; omega
  have hb : b < 3 := Nat.mod_lt _ (by decide)
  have hPb : (pathGraph b).edgeFinset.card = b - 1 := by interval_cases b <;> decide
  rw [hPb]
  interval_cases b <;> omega

theorem isInducedSubgraphFree_pathFour_pathFourExtremalGraph (n : ℕ) :
    (pathFourExtremalGraph n).IsInducedSubgraphFree (pathGraph 4) := by
  rw [← isCograph_iff_isInducedSubgraphFree, pathFourExtremalGraph_def]
  let a := (n - 2) / 3
  let b := (n - 2) % 3
  let A : SimpleGraph (Fin a × Fin 3) :=
    SimpleGraph.fromRel (fun x y : Fin a × Fin 3 ↦ x.1 = y.1 ∧ (pathGraph 3).Adj x.2 y.2)
  have hA : A.IsCograph := by
    rw [isCograph_iff_forall_four]
    rintro ⟨i₀, j₀⟩ ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨i₃, j₃⟩ ⟨h01, h12, h23, _, h03, _⟩
    have hadj : ∀ {u v : Fin a × Fin 3}, A.Adj u v → u.1 = v.1 ∧ (pathGraph 3).Adj u.2 v.2 :=
      fun huv ↦ by rcases huv with ⟨_, h⟩; exact h.elim id (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩)
    obtain ⟨hi01, hj01⟩ := hadj h01; obtain ⟨hi12, hj12⟩ := hadj h12
    obtain ⟨hi23, hj23⟩ := hadj h23; dsimp at hi01 hi12 hi23 hj01 hj12 hj23
    have hj02 : j₀.1 ≠ j₂.1 := fun h ↦ h03
      ((Prod.ext (hi01.trans hi12) (Fin.ext h) : (⟨i₀, j₀⟩ : Fin a × Fin 3) = ⟨i₂, j₂⟩) ▸ h23)
    have hj13 : j₁.1 ≠ j₃.1 := fun h ↦ h03
      ((Prod.ext (hi12.trans hi23) (Fin.ext h) : (⟨i₁, j₁⟩ : Fin a × Fin 3) = ⟨i₃, j₃⟩) ▸ h01)
    rw [pathGraph_adj] at hj01 hj12 hj23
    have := j₀.isLt; have := j₁.isLt; have := j₂.isLt; have := j₃.isLt; omega
  exact isCograph_top.join (hA.sum (isCograph_of_ncard_le_three (by rw [Nat.card_fin]; omega)))

/-- Every $H_{n,4}$ is topologically planar as a spanning subgraph of `joinK2Path (n - 2)`. -/
theorem isTopologicallyPlanar_pathFourExtremalGraph (n : ℕ) :
    (pathFourExtremalGraph n).IsTopologicallyPlanar := by
  let a := (n - 2) / 3; let b := (n - 2) % 3; let m := 3 * a + b
  let f : Fin 2 ⊕ ((Fin a × Fin 3) ⊕ Fin b) → Fin 2 ⊕ Fin m := fun x ↦ match x with
    | .inl u => .inl u
    | .inr (.inl (i, j)) => .inr ⟨3 * i.1 + j.1, by omega⟩
    | .inr (.inr r) => .inr ⟨3 * a + r.1, by omega⟩
  have hinj : Function.Injective f := by
    rintro (u | ⟨⟨i₁, j₁⟩⟩ | r₁) (v | ⟨⟨i₂, j₂⟩⟩ | r₂) h <;>
      simp only [f, Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff, reduceCtorEq] at h
    · exact congrArg Sum.inl (Fin.ext h)
    · have hi : i₁ = i₂ := Fin.ext (by omega); have hj : j₁ = j₂ := Fin.ext (by omega)
      subst hi hj; rfl
    · have := i₁.isLt; have := j₁.isLt; omega
    · have := i₂.isLt; have := j₂.isLt; omega
    · exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by omega))
  have hadj : ∀ x y, (pathFourExtremalGraph n).Adj x y → (joinK2Path m).Adj (f x) (f y) := by
    rintro (u | ⟨⟨i₁, j₁⟩⟩ | r₁) (v | ⟨⟨i₂, j₂⟩⟩ | r₂) huv
    · rw [pathFourExtremalGraph_adj_inl] at huv; simpa [f, joinK2Path_def] using huv
    · simp [f, joinK2Path_def]
    · simp [f, joinK2Path_def]
    · simp [f, joinK2Path_def]
    · rw [pathFourExtremalGraph_adj_inr_inl_inr_inl] at huv
      rcases huv with ⟨hi, hj⟩; dsimp at hi hj; simp only [Fin.ext_iff] at hi
      rw [pathGraph_adj] at hj; simp only [f, joinK2Path_def, join_adj_inr, pathGraph_adj]
      have := i₁.isLt; have := i₂.isLt; rcases hj with h | h <;> [left; right] <;> omega
    · exact absurd huv (pathFourExtremalGraph_not_adj_inr_inl_inr_inr n _ _)
    · simp [f, joinK2Path_def]
    · exact absurd huv (pathFourExtremalGraph_not_adj_inr_inr_inr_inl n _ _)
    · rw [pathFourExtremalGraph_adj_inr_inr_inr_inr, pathGraph_adj] at huv
      simp only [f, joinK2Path_def, join_adj_inr, pathGraph_adj]
      rcases huv with h | h <;> [left; right] <;> omega
  exact Copy.isTopologicallyPlanar { toHom := ⟨f, fun {x y} ↦ hadj x y⟩, injective' := hinj }
    (isTopologicallyPlanar_joinK2Path m)

/-- Lower bound for `inducedPlanarExtremalNumber n (pathGraph 4)` when `2 ≤ n`
(`main.tex:308, 604-605`). -/
theorem le_inducedPlanarExtremalNumber_pathFour {n : ℕ} (hn : 2 ≤ n) :
    8 * (n - 2) / 3 + 1 ≤ inducedPlanarExtremalNumber n (pathGraph 4) :=
  le_inducedPlanarExtremalNumber_of_exists (pathFourExtremalGraph_natCard hn)
    (isTopologicallyPlanar_pathFourExtremalGraph n)
    (isInducedSubgraphFree_pathFour_pathFourExtremalGraph n)
    (pathFourExtremalGraph_ncard_edgeSet n).ge

end LowerBounds

/-! ### 2. Seven-Vertex Planar Triangulations (`main.tex:613`, `Figure \ref{fig:7trhasP4}`) -/

section SevenVertexTriangulations

private lemma not_cograph_of_two_regular_five {W : Type*} [Fintype W] {S : SimpleGraph W}
    (hcard : Fintype.card W = 5) (hreg : ∀ w : W, (S.neighborSet w).ncard = 2)
    (hco : S.IsCograph) : False := by
  classical
  have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hconn : S.Connected := by
    by_contra hnc
    obtain ⟨A, hA, hAc, _⟩ := exists_cut_of_min_neighborSet hnc (fun x ↦ (hreg x).ge)
    have hun : A.ncard + Aᶜ.ncard = 5 := by
      rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card, hcard]
    omega
  obtain ⟨A, ⟨a, ha⟩, ⟨b, hb⟩, hall⟩ := exists_join_of_not_connected_compl
    ((hco.not_connected_or_not_connected_compl).resolve_left (not_not.mpr hconn))
  have h1 := Set.ncard_le_ncard (show Aᶜ ⊆ S.neighborSet a from fun y hy ↦ hall ha hy)
    (Set.toFinite _)
  have h2 := Set.ncard_le_ncard (show A ⊆ S.neighborSet b from fun y hy ↦ (hall hy hb).symm)
    (Set.toFinite _)
  rw [hreg a] at h1; rw [hreg b] at h2
  have hun : A.ncard + Aᶜ.ncard = 5 := by
    rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card, hcard]
  omega

private lemma not_isInducedSubgraphFree_pathFour_of_outerplanar_five_seven {W : Type*}
    [Fintype W] {N : SimpleGraph W} (hcard : Fintype.card W = 5)
    (hN : N.IsOuterplanar) (hE : N.edgeSet.ncard = 7)
    (hfree : N.IsInducedSubgraphFree (pathGraph 4)) : False := by
  classical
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
    have hun : A.ncard + Aᶜ.ncard = 5 := by
      rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card, hcard]
    have hc : Aᶜ.ncard = 5 - A.ncard := by omega
    rw [hc] at h2; have hA4 : A.ncard ≤ 4 := by omega
    interval_cases A.ncard <;> simp only [Nat.choose] at h1 h2 <;> omega
  obtain ⟨A, hAne, hAcne, hall⟩ := exists_join_of_not_connected_compl
    ((hco.not_connected_or_not_connected_compl).resolve_left (not_not.mpr hconn))
  have hA1 : 1 ≤ A.ncard := hAne.ncard_pos; have hAc1 : 1 ≤ Aᶜ.ncard := hAcne.ncard_pos
  have hun : A.ncard + Aᶜ.ncard = 5 := by
    rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card, hcard]
  have hstar : ∀ {S : Set W}, S.ncard = 1 → (∀ ⦃a b⦄, a ∈ S → b ∈ Sᶜ → N.Adj a b) → False :=
    fun {S} hS1 hSall ↦ by
      obtain ⟨c, hc⟩ := Set.ncard_eq_one.mp hS1
      have hcadj : ∀ w : W, w ≠ c → N.Adj c w := fun w hw ↦ hSall (hc ▸ rfl) (by simpa [hc])
      have hns : N.neighborSet c = ({c}ᶜ : Set W) := by
        ext w; exact ⟨fun h ↦ h.ne.symm, fun h ↦ hcadj w h⟩
      let M := N.induce (N.neighborSet c)
      have hMcard : Nat.card ↥(N.neighborSet c) = 4 := by
        rw [Nat.card_coe_set_eq, hns, Set.ncard_compl, Set.ncard_singleton,
          Nat.card_eq_fintype_card, hcard]
      have hME : M.edgeSet.ncard = 3 := by
        have hsp := ncard_edgeSet_eq_ncard_induce_compl_add_ncard N c
        have hce : (N.induce ({c}ᶜ : Set W)).edgeSet.ncard = M.edgeSet.ncard := by
          dsimp [M]; rw [hns]
        rw [hns, Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card, hcard] at hsp
        omega
      have hMac : M.IsAcyclic := hN.isAcyclic_induce_neighborSet c
      have hMconn : M.Connected :=
        (isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card.mpr ⟨hMac, by omega⟩).connected
      have : Nonempty ↥(N.neighborSet c) := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card _)).1
      have : Nontrivial ↥(N.neighborSet c) := by
        rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card]; omega
      obtain ⟨B, hBne, hBcne, hBall⟩ := exists_join_of_not_connected_compl
        (((hco.induce _).not_connected_or_not_connected_compl).resolve_left (not_not.mpr hMconn))
      have hunB : B.ncard + Bᶜ.ncard = 4 := by rw [Set.ncard_add_ncard_compl, hMcard]
      have hB1 : 1 ≤ B.ncard := hBne.ncard_pos; have hBc1 : 1 ≤ Bᶜ.ncard := hBcne.ncard_pos
      have hone : ∀ {U : Set ↥(N.neighborSet c)}, U.ncard = 1 →
          (∀ ⦃u v⦄, u ∈ U → v ∈ Uᶜ → M.Adj u v) → False := fun {U} hU1 hUall ↦ by
        obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hU1
        have hA' : ({c, z.1} : Set W).ncard = 2 := Set.ncard_pair z.2.ne
        let T : Set W := Subtype.val '' ({z}ᶜ : Set ↥(N.neighborSet c))
        have hTcard : T.ncard = 3 := by
          rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_compl,
            Set.ncard_singleton, hMcard]
        refine not_k23_of_join hN hA'.ge hTcard.ge ?_ ?_
        · rw [Set.disjoint_iff]; rintro _ ⟨(rfl | rfl), ⟨y, hy, h⟩⟩
          · exact y.2.ne h.symm
          · exact hy (Subtype.ext h)
        · rintro a (rfl | rfl) b ⟨y, hy, rfl⟩
          · exact y.2
          · exact hUall (hz ▸ rfl) (by simpa [hz] using hy)
      rcases (by omega : B.ncard = 1 ∨ B.ncard = 2 ∨ B.ncard = 3) with h1 | h2 | h3
      · exact hone h1 hBall
      · have hspM := ncard_edgeSet_eq_ncard_induce_add_of_all_cross B hBall
        dsimp [M] at hME
        rw [h2, (by omega : Bᶜ.ncard = 2)] at hspM; omega
      · exact hone (by omega : Bᶜ.ncard = 1) (fun u v hu hv ↦ (hBall (by simpa using hv) hu).symm)
  have hA4 : A.ncard ≤ 4 := by omega
  interval_cases hA : A.ncard
  · exact hstar hA hall
  · exact not_k23_of_join hN hA.ge (by omega) disjoint_compl_right (fun a ha b hb ↦ hall ha hb)
  · exact not_k23_of_join hN (by omega) hA.ge disjoint_compl_left
      (fun a ha b hb ↦ (hall hb ha).symm)
  · exact hstar (by omega : Aᶜ.ncard = 1) (fun a b ha hb ↦ (hall (by simpa using hb) ha).symm)

private lemma not_isInducedSubgraphFree_pathFour_of_four_regular_six_plus_one
    {G : SimpleGraph (Fin 7)} {v : Fin 7} (hdegv : (G.neighborSet v).ncard = 3)
    (hreg : ∀ w : ↥({v}ᶜ : Set (Fin 7)),
      ((G.induce ({v}ᶜ : Set (Fin 7))).neighborSet w).ncard = 4)
    (hfree : G.IsInducedSubgraphFree (pathGraph 4)) : False := by
  classical
  let H := G.induce ({v}ᶜ : Set (Fin 7))
  have hv : G.degree v = 3 := by rwa [← ncard_neighborSet_eq_degree]
  have hHreg : ∀ w : ↥({v}ᶜ : Set (Fin 7)), H.degree w = 4 := fun w ↦ by
    dsimp [H]; rw [← ncard_neighborSet_eq_degree]; exact hreg w
  have hHcard : Fintype.card ↥({v}ᶜ : Set (Fin 7)) = 6 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_compl,
      Set.ncard_singleton, Nat.card_fin]
  have hex_op : ∀ w : ↥({v}ᶜ : Set (Fin 7)),
      ∃ op : ↥({v}ᶜ : Set (Fin 7)), op ≠ w ∧ ¬ H.Adj w op ∧
        ∀ z, z ≠ w → ¬ H.Adj w z → z = op := fun w ↦ by
    have hcomp_card : (insert w (H.neighborFinset w))ᶜ.card = 1 := by
      rw [Finset.card_compl, Finset.card_insert_of_notMem (by simp [mem_neighborFinset]),
        card_neighborFinset_eq_degree, hHreg w, hHcard]
    obtain ⟨op, hop⟩ := Finset.card_eq_one.mp hcomp_card
    have hop_mem : op ∈ (insert w (H.neighborFinset w))ᶜ := by
      rw [hop]; exact Finset.mem_singleton_self op
    simp only [Finset.mem_compl, Finset.mem_insert, mem_neighborFinset, not_or] at hop_mem
    refine ⟨op, hop_mem.1, hop_mem.2, fun z hzw hnz ↦ ?_⟩
    have hz_mem : z ∈ (insert w (H.neighborFinset w))ᶜ := by simp [mem_neighborFinset, hzw, hnz]
    rwa [hop, Finset.mem_singleton] at hz_mem
  choose op hop_ne hop_nadj hop_uniq using hex_op
  have hop_inv : ∀ w, op (op w) = w := fun w ↦
    (hop_uniq (op w) w (hop_ne w).symm (fun h ↦ hop_nadj w h.symm)).symm
  let A : Finset ↥({v}ᶜ : Set (Fin 7)) := Finset.univ.filter fun w ↦ G.Adj v w.1
  have hA_card : A.card = 3 := by
    rw [← hv, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ w.1)
      (fun w hw ↦ by rw [mem_neighborFinset]; exact (Finset.mem_filter.mp hw).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun u hu ↦ ⟨⟨u, ((G.mem_neighborFinset v u).mp hu).ne.symm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.mem_neighborFinset v u).mp hu⟩, rfl⟩)
  have hex_cross : ∃ y ∈ A, op y ∉ A := by
    by_contra h; push Not at h
    obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have hsub : {y₁, op y₁} ⊆ A := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> [exact hy₁; exact h y₁ hy₁]
    have hrem : (A \ {y₁, op y₁}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, hA_card, Finset.card_pair (hop_ne y₁).symm]
    obtain ⟨y₂, hy₂eq⟩ := Finset.card_eq_one.mp hrem
    have hy₂ : y₂ ∈ A \ {y₁, op y₁} := by rw [hy₂eq]; exact Finset.mem_singleton_self y₂
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hy₂
    have hop2_in : op y₂ ∈ A \ {y₁, op y₁} := by
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨h y₂ hy₂.1, fun hEq ↦ hy₂.2.2 ?_, fun hEq ↦ hy₂.2.1 ?_⟩
      · rw [← hEq, hop_inv]
      · have := congrArg op hEq; simpa [hop_inv] using this
    rw [hy₂eq, Finset.mem_singleton] at hop2_in
    exact hop_ne y₂ hop2_in
  obtain ⟨y, hyA, hopy_nA⟩ := hex_cross
  have hAc_card : Aᶜ.card = 3 := by rw [Finset.card_compl, hHcard, hA_card]
  obtain ⟨z, hz⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem (Finset.mem_compl.mpr hopy_nA), hAc_card]; decide :
      0 < (Aᶜ.erase (op y)).card)
  rw [Finset.mem_erase, Finset.mem_compl] at hz
  have hzy : z ≠ y := fun h ↦ hz.2 (h ▸ hyA)
  have hyz : H.Adj y z := by by_contra h; exact hz.1 (hop_uniq y z hzy h)
  have hzopy : H.Adj z (op y) := by
    by_contra h; have heq := hop_uniq (op y) z hz.1 (fun h' ↦ h h'.symm)
    rw [hop_inv] at heq; exact hzy heq
  rw [isInducedSubgraphFree_pathFour_iff] at hfree
  exact hfree v y.1 z.1 (op y).1 ⟨(Finset.mem_filter.mp hyA).2, hyz, hzopy,
    fun h ↦ hz.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩),
    fun h ↦ hopy_nA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩),
    fun h ↦ hop_nadj y h⟩

private lemma not_planar_cograph_join_of_small {G : SimpleGraph (Fin 7)}
    (hpl : G.IsTopologicallyPlanar) (hedges : G.edgeSet.ncard = 15)
    (hfree : G.IsInducedSubgraphFree (pathGraph 4)) (hge : ∀ v : Fin 7, 4 ≤ (G.neighborSet v).ncard)
    {A : Set (Fin 7)} (hA1 : 1 ≤ A.ncard) (hA3 : A.ncard ≤ 3)
    (hall : ∀ ⦃a b⦄, a ∈ A → b ∈ Aᶜ → G.Adj a b) : False := by
  classical
  have hun : A.ncard + Aᶜ.ncard = 7 := by rw [Set.ncard_add_ncard_compl, Nat.card_fin]
  interval_cases hA : A.ncard
  · obtain ⟨u, huA⟩ := Set.ncard_eq_one.mp hA
    have hu_adj : ∀ w : Fin 7, w ≠ u → G.Adj u w := fun w hw ↦
      hall (huA ▸ rfl) (by simpa [huA] using hw)
    have hns : G.neighborSet u = ({u}ᶜ : Set (Fin 7)) := by
      ext w; exact ⟨fun h ↦ h.ne.symm, fun h ↦ hu_adj w h⟩
    let H := G.induce ({u}ᶜ : Set (Fin 7))
    have hHE : H.edgeSet.ncard = 9 := by
      have hsp := ncard_edgeSet_eq_ncard_induce_compl_add_ncard G u
      change G.edgeSet.ncard = H.edgeSet.ncard + (G.neighborSet u).ncard at hsp
      rw [hns, Set.ncard_compl, Set.ncard_singleton, Nat.card_fin] at hsp; omega
    have hHdeg_ge : ∀ x : ↥({u}ᶜ : Set (Fin 7)), 3 ≤ (H.neighborSet x).ncard := fun x ↦ by
      have hsub : G.neighborSet x.1 ⊆ insert u (Subtype.val '' H.neighborSet x) := fun w hw ↦ by
        by_cases hwu : w = u
        · exact hwu.symm ▸ Set.mem_insert u _
        · exact Set.mem_insert_of_mem u ⟨⟨w, hwu⟩, hw, rfl⟩
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      have h1 : (insert u (Subtype.val '' H.neighborSet x)).ncard =
          (H.neighborSet x).ncard + 1 := by
        rw [Set.ncard_insert_of_notMem (by rintro ⟨y, _, hy⟩; exact y.2 hy),
          Set.ncard_image_of_injective _ Subtype.val_injective]
      have := hge x.1; omega
    have hHcard : Nat.card ↥({u}ᶜ : Set (Fin 7)) = 6 := by
      rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton, Nat.card_fin]
    have hHcardF : Fintype.card ↥({u}ᶜ : Set (Fin 7)) = 6 := by rwa [← Nat.card_eq_fintype_card]
    have hHdeg : ∀ x : ↥({u}ᶜ : Set (Fin 7)), (H.neighborSet x).ncard = 3 :=
      forall_eq_of_le_of_sum_eq hHdeg_ge
        (by rw [sum_ncard_neighborSet_eq_two_mul_ncard_edgeSet, hHE, hHcardF])
    have : Nonempty ↥({u}ᶜ : Set (Fin 7)) := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card _)).1
    have : Nontrivial ↥({u}ᶜ : Set (Fin 7)) := by
      rw [← Fintype.one_lt_card_iff_nontrivial, hHcardF]; decide
    have hHconn : H.Connected := by
      by_contra hnc
      obtain ⟨C, hC, hCc, _⟩ := exists_cut_of_min_neighborSet hnc (fun x ↦ (hHdeg x).ge)
      have hunC : C.ncard + Cᶜ.ncard = 6 := by rw [Set.ncard_add_ncard_compl, hHcard]
      omega
    obtain ⟨C, ⟨c, hc⟩, ⟨d, hd⟩, hCall⟩ := exists_join_of_not_connected_compl
      ((((isCograph_iff_isInducedSubgraphFree G).mpr hfree).induce
        _).not_connected_or_not_connected_compl.resolve_left (not_not.mpr hHconn))
    have h1' := Set.ncard_le_ncard (show Cᶜ ⊆ H.neighborSet c from fun y hy ↦ hCall hc hy)
      (Set.toFinite _)
    have h2' := Set.ncard_le_ncard (show C ⊆ H.neighborSet d from fun y hy ↦ (hCall hy hd).symm)
      (Set.toFinite _)
    rw [hHdeg c] at h1'; rw [hHdeg d] at h2'
    have hunC : C.ncard + Cᶜ.ncard = 6 := by rw [Set.ncard_add_ncard_compl, hHcard]
    exact not_k33_of_join (hpl.induce ({u}ᶜ : Set (Fin 7)))
      (by omega) (by omega) disjoint_compl_right (fun a ha b hb ↦ hCall ha hb)
  · let H := G.induce Aᶜ
    have hAc5 : Aᶜ.ncard = 5 := by omega
    have hsplit := ncard_edgeSet_eq_ncard_induce_add_of_all_cross A hall
    change G.edgeSet.ncard =
      (G.induce A).edgeSet.ncard + H.edgeSet.ncard + A.ncard * Aᶜ.ncard at hsplit
    have hAedge : (G.induce A).edgeSet.ncard ≤ 1 := by
      have := ncard_edgeSet_le_choose_two (G.induce A)
      rw [Nat.card_coe_set_eq, hA] at this; exact this
    have hHedge_le : H.edgeSet.ncard ≤ 5 := by rw [hA, hAc5] at hsplit; omega
    have hHdeg_ge : ∀ b : ↥Aᶜ, 2 ≤ (H.neighborSet b).ncard := fun b ↦ by
      have hsub : G.neighborSet b.1 ⊆ A ∪ Subtype.val '' H.neighborSet b := fun w hw ↦ by
        by_cases hwA : w ∈ A <;> [exact Or.inl hwA; exact Or.inr ⟨⟨w, hwA⟩, hw, rfl⟩]
      have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        (Set.ncard_union_le A (Subtype.val '' H.neighborSet b))
      rw [Set.ncard_image_of_injective _ Subtype.val_injective, hA] at hle
      have := hge b.1; omega
    have hAcF : Fintype.card ↥Aᶜ = 5 := by rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hHsum_ge : 10 ≤ ∑ b : ↥Aᶜ, (H.neighborSet b).ncard := by
      calc 10 = ∑ _b : ↥Aᶜ, 2 := by rw [Finset.sum_const, Finset.card_univ, hAcF, smul_eq_mul]
      _ ≤ ∑ b : ↥Aᶜ, (H.neighborSet b).ncard := Finset.sum_le_sum fun b _ ↦ hHdeg_ge b
    rw [sum_ncard_neighborSet_eq_two_mul_ncard_edgeSet] at hHsum_ge
    have hHedge_eq : H.edgeSet.ncard = 5 := by omega
    have hHdeg_eq : ∀ b : ↥Aᶜ, (H.neighborSet b).ncard = 2 :=
      forall_eq_of_le_of_sum_eq hHdeg_ge
        (by rw [sum_ncard_neighborSet_eq_two_mul_ncard_edgeSet, hHedge_eq, hAcF])
    exact not_cograph_of_two_regular_five hAcF hHdeg_eq
      (((isCograph_iff_isInducedSubgraphFree G).mpr hfree).induce Aᶜ)
  · exact not_k33_of_join hpl hA.ge (by omega) disjoint_compl_right (fun a ha b hb ↦ hall ha hb)

/-- Seven-vertex planar triangulation obstruction (`main.tex:613`, `Figure \ref{fig:7trhasP4}`):
every 7-vertex planar triangulation (`15` edges) contains an induced $P_4$. -/
theorem triangulation_seven_not_isInducedSubgraphFree_pathFour {V : Type*} [Finite V]
    {G : SimpleGraph V} (hcard : Nat.card V = 7) (hpl : G.IsTopologicallyPlanar)
    (hedges : G.edgeSet.ncard = 15) :
    ¬ G.IsInducedSubgraphFree (pathGraph 4) := by
  classical
  let _ := Fintype.ofFinite V
  have hfin7 : Fintype.card V = 7 := by rwa [← Nat.card_eq_fintype_card]
  let e : Fin 7 ≃ V := (Fintype.equivFinOfCardEq hfin7).symm
  let G' : SimpleGraph (Fin 7) := G.comap e
  let iso : G' ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hpl' : G'.IsTopologicallyPlanar := (iso.isTopologicallyPlanar_iff).mpr hpl
  have hedges' : G'.edgeSet.ncard = 15 := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr iso.mapEdgeSet, Nat.card_coe_set_eq, hedges]
  intro hfree
  have hfree' : G'.IsInducedSubgraphFree (pathGraph 4) :=
    (iso.isInducedSubgraphFree_iff_left (pathGraph 4)).mpr hfree
  have hge3 : ∀ v : Fin 7, 3 ≤ (G'.neighborSet v).ncard := fun v ↦ by
    by_contra hlt
    have hsplit := ncard_edgeSet_eq_ncard_induce_compl_add_ncard G' v
    have hcompl_card : ({v}ᶜ : Set (Fin 7)).ncard = 6 := by
      rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_fin]
    have hle12 := ncard_edgeSet_induce_le_three_mul_sub_six hpl' (s := ({v}ᶜ : Set (Fin 7)))
      (by omega)
    rw [hcompl_card] at hle12; omega
  by_cases hex3 : ∃ v : Fin 7, (G'.neighborSet v).ncard = 3
  · obtain ⟨v, hv⟩ := hex3
    let H := G'.induce ({v}ᶜ : Set (Fin 7))
    have hHpl : H.IsTopologicallyPlanar := hpl'.induce _
    have hHfree : H.IsInducedSubgraphFree (pathGraph 4) := hfree'.induce _
    have hHE : H.edgeSet.ncard = 12 := by
      have hsp := ncard_edgeSet_eq_ncard_induce_compl_add_ncard G' v
      change G'.edgeSet.ncard = H.edgeSet.ncard + (G'.neighborSet v).ncard at hsp; omega
    have hHcard : Nat.card ↥({v}ᶜ : Set (Fin 7)) = 6 := by
      rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton, Nat.card_fin]
    have hHcardF : Fintype.card ↥({v}ᶜ : Set (Fin 7)) = 6 := by rwa [← Nat.card_eq_fintype_card]
    have hHge3 : ∀ w : ↥({v}ᶜ : Set (Fin 7)), 3 ≤ (H.neighborSet w).ncard := fun w ↦ by
      by_contra hlt
      have hsplit := ncard_edgeSet_eq_ncard_induce_compl_add_ncard H w
      have hcompl_card : ({w}ᶜ : Set ↥({v}ᶜ : Set (Fin 7))).ncard = 5 := by
        rw [Set.ncard_compl, Set.ncard_singleton, hHcard]
      have hle9 := ncard_edgeSet_induce_le_three_mul_sub_six hHpl
        (s := ({w}ᶜ : Set ↥({v}ᶜ : Set (Fin 7)))) (by omega)
      rw [hcompl_card] at hle9; omega
    have hHle5 : ∀ w : ↥({v}ᶜ : Set (Fin 7)), (H.neighborSet w).ncard ≤ 5 := fun w ↦ by
      rw [ncard_neighborSet_eq_degree]; have := H.degree_lt_card_verts w; omega
    by_cases hex5 : ∃ w : ↥({v}ᶜ : Set (Fin 7)), (H.neighborSet w).ncard = 5
    · obtain ⟨w, hw⟩ := hex5
      have hns : H.neighborSet w = ({w}ᶜ : Set ↥({v}ᶜ : Set (Fin 7))) := by
        refine Set.eq_of_subset_of_ncard_le (fun x hx ↦ H.ne_of_adj hx.symm) ?_ (Set.toFinite _)
        rw [Set.ncard_compl, Set.ncard_singleton, hHcard, hw]
      let N := H.induce (H.neighborSet w)
      have hNE : N.edgeSet.ncard = 7 := by
        have hsp := ncard_edgeSet_eq_ncard_induce_compl_add_ncard H w
        have hce : N.edgeSet.ncard =
            (H.induce ({w}ᶜ : Set ↥({v}ᶜ : Set (Fin 7)))).edgeSet.ncard := by dsimp [N]; rw [hns]
        omega
      exact not_isInducedSubgraphFree_pathFour_of_outerplanar_five_seven
        (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hw])
        (hHpl.isOuterplanar_induce_neighborSet w) hNE (hHfree.induce _)
    · push Not at hex5
      have hHreg : ∀ w : ↥({v}ᶜ : Set (Fin 7)), (H.neighborSet w).ncard = 4 :=
        forall_eq_of_ge_of_sum_eq
          (fun x ↦ Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne (hHle5 x) (hex5 x)))
          (by rw [sum_ncard_neighborSet_eq_two_mul_ncard_edgeSet, hHE, hHcardF])
      exact not_isInducedSubgraphFree_pathFour_of_four_regular_six_plus_one hv hHreg hfree'
  · push Not at hex3
    have hge4 : ∀ v : Fin 7, 4 ≤ (G'.neighborSet v).ncard := fun v ↦
      Nat.lt_of_le_of_ne (hge3 v) (Ne.symm (hex3 v))
    have hGco : G'.IsCograph := (isCograph_iff_isInducedSubgraphFree G').mpr hfree'
    have hGconn : G'.Connected := by
      by_contra hnc
      obtain ⟨A, hA, hAc, _⟩ := exists_cut_of_min_neighborSet hnc hge4
      have hun : A.ncard + Aᶜ.ncard = 7 := by rw [Set.ncard_add_ncard_compl, Nat.card_fin]
      omega
    obtain ⟨A, hAne, hAcne, hall⟩ := exists_join_of_not_connected_compl
      ((hGco.not_connected_or_not_connected_compl).resolve_left (not_not.mpr hGconn))
    have hA1 : 1 ≤ A.ncard := hAne.ncard_pos; have hAc1 : 1 ≤ Aᶜ.ncard := hAcne.ncard_pos
    have hun : A.ncard + Aᶜ.ncard = 7 := by rw [Set.ncard_add_ncard_compl, Nat.card_fin]
    rcases le_or_gt A.ncard 3 with hA3 | hA4
    · exact not_planar_cograph_join_of_small hpl' hedges' hfree' hge4 hA1 hA3 hall
    · exact not_planar_cograph_join_of_small hpl' hedges' hfree' hge4 hAc1 (by omega)
        (fun a b ha hb ↦ (hall (by simpa using hb) ha).symm)

/-- Upper bound for `n = 7` (`main.tex:613`): every 7-vertex planar $P_4^{\mathrm{ind}}$-free
graph has at most `14` edges. -/
theorem ncard_edgeSet_pathFour_free_le_seven {V : Type*} [Finite V] {G : SimpleGraph V}
    (hcard : Nat.card V = 7) (hpl : G.IsTopologicallyPlanar)
    (hfree : G.IsInducedSubgraphFree (pathGraph 4)) : G.edgeSet.ncard ≤ 14 := by
  have hle15 := hpl.euler_edge_bounds.1 (by omega)
  rw [hcard] at hle15
  by_contra hgt
  exact triangulation_seven_not_isInducedSubgraphFree_pathFour hcard hpl (by omega) hfree

/-- Exact extremal number at `n = 7` (`Theorem \ref{P_4}`, `main.tex:308, 613`):
$\mathrm{ex}_{\mathcal{P}}(7, P_4^{\mathrm{ind}}) = 14$. -/
theorem inducedPlanarExtremalNumber_pathFour_seven :
    inducedPlanarExtremalNumber 7 (pathGraph 4) = 14 := by
  refine le_antisymm ?_ ?_
  · rw [inducedPlanarExtremalNumber_le_iff]
    intro G hpl hfree; exact ncard_edgeSet_pathFour_free_le_seven (Nat.card_fin 7) hpl hfree
  · simpa using le_inducedPlanarExtremalNumber_pathFour (n := 7) (by decide)

end SevenVertexTriangulations

end Papers.arxiv_2604_25829
