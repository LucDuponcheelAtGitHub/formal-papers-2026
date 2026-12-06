module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, Paul G Spirakis,
   "Exploration of Always $S$-Connected Temporal Graphs", arXiv:2602.19657v1,
   https://arxiv.org/abs/2602.19657. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19657.SConnectedExploration
public import Papers.arxiv_2602_19657.Treewidth
public import Papers.arxiv_2602_19657.Outerplanar
public import Papers.arxiv_2602_19657.Grids
public import Papers.arxiv_2602_19657.IntervalExploration

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Degenerate Joint Witnesses

This module constructs concrete, non-degenerate, time-varying temporal graphs inhabiting the joint
hypotheses of every main theorem in the formalization (without resorting to empty, singleton,
complete, or static graphs):

* `Papers.arxiv_2602_19657.witness_always_S_connected`: a genuinely disconnected-snapshot,
  time-varying always-$S$-connected temporal graph on `Fin 6` (`|S| = 2`, `|X| = 4`), jointly
  inhabiting `exploring_S_always_connected` and `total_exploration_m_agents`.
* `Papers.arxiv_2602_19657.witness_treewidth_outerplanar_division`: a time-varying
  always-connected temporal $C_4$ on `Fin 4` that is outerplanar, has `1 ≤ treewidth ≤ 2`, and
  admits a concrete strict `(2, 2)`-division, jointly inhabiting `treewidth_exploration`,
  `outerplanar_exploration`, and `exploration_of_strictDivision_single_agent`.
* `Papers.arxiv_2602_19657.witness_grid_temporal`: a time-varying always-connected temporal
  spanning subgraph of `gridGraph 2 4` whose underlying graph equals `gridGraph 2 4`, jointly
  inhabiting `grid_exploration` and `grid_exploration_const_m`.
* `Papers.arxiv_2602_19657.witness_interval_temporal`: a time-varying always-connected temporal
  interval graph on `Fin 27` with underlying graph `squaredPathGraph 27` (`n^(2/3) = 9`, `χ_i = 3`,
  `k = 3`), jointly inhabiting `exists_interval_clique_threshold`,
  `exists_strictDivision_intervalGraph`, and `intervalGraph_exploration`.
-/

public section

namespace Papers.arxiv_2602_19657

section SConnectedWitness

/-- Even snapshot on `Fin 6`: two disjoint stars `{0, 1, 2}` (center `0`) and `{3, 4, 5}`
(center `3`). -/
private def sConnSnapEven : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 0) ∨
    (u = 3 ∧ (v = 4 ∨ v = 5)) ∨ ((u = 4 ∨ u = 5) ∧ v = 3)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, h⟩ | ⟨h, rfl⟩ | ⟨rfl, h⟩ | ⟨h, rfl⟩
    · exact Or.inr (Or.inl ⟨h, rfl⟩)
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr (Or.inr (Or.inr ⟨h, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Odd snapshot on `Fin 6`: two disjoint stars `{0, 1, 4}` (center `0`) and `{3, 2, 5}`
(center `3`). -/
private def sConnSnapOdd : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 4)) ∨ ((u = 1 ∨ u = 4) ∧ v = 0) ∨
    (u = 3 ∧ (v = 2 ∨ v = 5)) ∨ ((u = 2 ∨ u = 5) ∧ v = 3)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, h⟩ | ⟨h, rfl⟩ | ⟨rfl, h⟩ | ⟨h, rfl⟩
    · exact Or.inr (Or.inl ⟨h, rfl⟩)
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr (Or.inr (Or.inr ⟨h, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Alternating two-component always-`{0, 3}`-connected temporal graph on `Fin 6`. -/
private def sConnTemporal (T : ℕ) : TemporalGraph (Fin 6) T :=
  fun t ↦ if t.val % 2 = 0 then sConnSnapEven else sConnSnapOdd

private lemma not_reachable_sConnSnapEven : ¬ sConnSnapEven.Reachable (0 : Fin 6) 3 := by
  intro ⟨p⟩
  have hinv : ∀ {u v : Fin 6}, sConnSnapEven.Walk u v → u.val < 3 → v.val < 3 := by
    intro u v w
    induction w with
    | nil => intro h; exact h
    | @cons a b c hab _ ih =>
      intro ha
      apply ih
      fin_cases a <;> fin_cases b <;> simp [sConnSnapEven] at hab ha ⊢
  have hlt := hinv p (by decide)
  exact absurd hlt (by decide)

/-- Non-degenerate joint witness for always-$S$-connected exploration
(`exploring_S_always_connected` and `total_exploration_m_agents`): for every lifetime `T ≥ 2`,
there exists a time-varying always-$S$-connected temporal graph `G` on `Fin 6` with `S = {0, 3}`
and `X = {1, 2, 4, 5}` that is genuinely not always-connected, has distinct snapshots `0` and `1`,
and has underlying graph distinct from `⊥` and `⊤`. -/
theorem witness_always_S_connected (T : ℕ) (hT : 2 ≤ T) :
    ∃ (G : TemporalGraph (Fin 6) T) (S X : Finset (Fin 6)),
      S.Nonempty ∧ 2 ≤ X.card ∧ Disjoint S X ∧
      G.IsAlwaysSConnected (S : Set (Fin 6)) ∧
      ¬ G.IsAlwaysConnected ∧
      G ⟨0, by omega⟩ ≠ G ⟨1, by omega⟩ ∧
      G.underlying ≠ ⊥ ∧ G.underlying ≠ ⊤ := by
  refine ⟨sConnTemporal T, {0, 3}, {1, 2, 4, 5}, by simp, by decide, by decide, ?_, ?_, ?_, ?_,
    ?_⟩
  · rw [TemporalGraph.isAlwaysSConnected_iff]
    intro t v
    dsimp only [sConnTemporal]
    split_ifs
    · fin_cases v
      · exact ⟨0, by simp, SimpleGraph.Reachable.refl _⟩
      · exact ⟨0, by simp, SimpleGraph.Adj.reachable (by simp [sConnSnapEven])⟩
      · exact ⟨0, by simp, SimpleGraph.Adj.reachable (by simp [sConnSnapEven])⟩
      · exact ⟨3, by simp, SimpleGraph.Reachable.refl _⟩
      · exact ⟨3, by simp, SimpleGraph.Adj.reachable (by simp [sConnSnapEven])⟩
      · exact ⟨3, by simp, SimpleGraph.Adj.reachable (by simp [sConnSnapEven])⟩
    · fin_cases v
      · exact ⟨0, by simp, SimpleGraph.Reachable.refl _⟩
      · exact ⟨0, by simp, SimpleGraph.Adj.reachable (by simp [sConnSnapOdd])⟩
      · exact ⟨3, by simp, SimpleGraph.Adj.reachable (by simp [sConnSnapOdd])⟩
      · exact ⟨3, by simp, SimpleGraph.Reachable.refl _⟩
      · exact ⟨0, by simp, SimpleGraph.Adj.reachable (by simp [sConnSnapOdd])⟩
      · exact ⟨3, by simp, SimpleGraph.Adj.reachable (by simp [sConnSnapOdd])⟩
  · intro hconn
    rw [TemporalGraph.isAlwaysConnected_iff] at hconn
    have h0 := hconn ⟨0, by omega⟩
    have hreach : sConnSnapEven.Reachable 0 3 := by
      simpa [sConnTemporal] using h0 0 3
    exact not_reachable_sConnSnapEven hreach
  · intro heq
    have hadj : (sConnTemporal T ⟨0, by omega⟩).Adj 0 2 := by
      simp [sConnTemporal, sConnSnapEven]
    rw [heq] at hadj
    simp [sConnTemporal, sConnSnapOdd] at hadj
  · intro hbot
    have hadj : (sConnTemporal T).underlying.Adj 0 1 := by
      rw [TemporalGraph.underlying_adj_iff]
      exact ⟨⟨0, by omega⟩, by simp [sConnTemporal, sConnSnapEven]⟩
    rw [hbot] at hadj
    exact hadj
  · intro htop
    have hadj : (sConnTemporal T).underlying.Adj 0 3 := by
      rw [htop]; decide
    rw [TemporalGraph.underlying_adj_iff] at hadj
    obtain ⟨t, ht⟩ := hadj
    dsimp only [sConnTemporal] at ht
    split_ifs at ht <;> simp [sConnSnapEven, sConnSnapOdd] at ht

end SConnectedWitness

section OuterplanarTreewidthWitness

/-- Even spanning path `0 - 1 - 2 - 3` inside $C_4$. -/
private def c4SnapEven : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Odd spanning path `1 - 2 - 3 - 0` inside $C_4$. -/
private def c4SnapOdd : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- The 4-cycle graph $C_4$ on `Fin 4`. -/
private def c4Graph : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Alternating temporal $C_4$ on `Fin 4`. -/
private def c4Temporal (T : ℕ) : TemporalGraph (Fin 4) T :=
  fun t ↦ if t.val % 2 = 0 then c4SnapEven else c4SnapOdd

private lemma c4Graph_edgeSet_ncard : c4Graph.edgeSet.ncard = 4 := by
  classical
  have hfin : c4Graph.edgeFinset = {s(0, 1), s(1, 2), s(2, 3), s(3, 0)} := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_insert,
        Finset.mem_singleton, Sym2.eq_iff]
      fin_cases u <;> fin_cases v <;> simp [c4Graph]
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, hfin]
  decide

private lemma completeGraph_fin4_edgeSet_ncard :
    (SimpleGraph.completeGraph (Fin 4)).edgeSet.ncard = 6 := by
  have hcard : (SimpleGraph.completeGraph (Fin 4)).edgeFinset.card = 6 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, hcard]

private lemma completeBipartiteGraph_fin2_fin3_edgeSet_ncard :
    (completeBipartiteGraph (Fin 2) (Fin 3)).edgeSet.ncard = 6 := by
  classical
  let f : Fin 2 × Fin 3 → Sym2 (Fin 2 ⊕ Fin 3) := fun p ↦ s(Sum.inl p.1, Sum.inr p.2)
  have hfin : (completeBipartiteGraph (Fin 2) (Fin 3)).edgeFinset =
      Finset.univ.image f := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_image,
        Finset.mem_univ, true_and, f, Sym2.eq_iff, Prod.exists,
        completeBipartiteGraph_adj]
      cases u <;> cases v <;> simp [eq_comm]
  have hinj : Function.Injective f := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    simp only [f, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false]
      at h
    exact Prod.ext h.1 h.2
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, hfin,
    Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

private lemma c4Graph_isOuterplanar : c4Graph.IsOuterplanar := by
  rw [SimpleGraph.isOuterplanar_iff]
  constructor
  · intro hmin
    have hle := hmin.ncard_edgeSet_le
    rw [c4Graph_edgeSet_ncard, completeGraph_fin4_edgeSet_ncard] at hle
    omega
  · intro hmin
    have hle := hmin.ncard_edgeSet_le
    rw [c4Graph_edgeSet_ncard, completeBipartiteGraph_fin2_fin3_edgeSet_ncard] at hle
    omega

/-- Non-degenerate joint witness for `treewidth_exploration`, `treewidth_exploration_eq`,
`outerplanar_exploration`, and `exploration_of_strictDivision_single_agent`: for every lifetime
`T ≥ 2`, there exists a time-varying always-connected temporal graph `G` on `Fin 4` whose
underlying graph is $C_4$ (`IsOuterplanar`, `1 ≤ treewidth ≤ 2`, distinct from `⊥` and `⊤`) and
which admits a strict `(2, 2)`-division with constant `1`. -/
theorem witness_treewidth_outerplanar_division (T : ℕ) (hT : 2 ≤ T) :
    ∃ (G : TemporalGraph (Fin 4) T) (D : RBDivision G.underlying 2 2),
      G.IsAlwaysConnected ∧
      G ⟨0, by omega⟩ ≠ G ⟨1, by omega⟩ ∧
      G.underlying ≠ ⊥ ∧ G.underlying ≠ ⊤ ∧
      G.underlying.IsOuterplanar ∧
      1 ≤ G.underlying.treewidth ∧ G.underlying.treewidth ≤ 2 ∧
      D.IsStrict 1 := by
  classical
  have hU : (c4Temporal T).underlying = c4Graph := by
    ext u v
    rw [TemporalGraph.underlying_adj_iff]
    constructor
    · rintro ⟨t, ht⟩
      dsimp only [c4Temporal] at ht
      split_ifs at ht
      · fin_cases u <;> fin_cases v <;> simp [c4SnapEven, c4Graph] at ht ⊢
      · fin_cases u <;> fin_cases v <;> simp [c4SnapOdd, c4Graph] at ht ⊢
    · intro h
      fin_cases u <;> fin_cases v <;> simp [c4Graph] at h
      · exact ⟨⟨0, by omega⟩, by simp [c4Temporal, c4SnapEven]⟩
      · exact ⟨⟨1, by omega⟩, by simp [c4Temporal, c4SnapOdd]⟩
      · exact ⟨⟨0, by omega⟩, by simp [c4Temporal, c4SnapEven]⟩
      · exact ⟨⟨0, by omega⟩, by simp [c4Temporal, c4SnapEven]⟩
      · exact ⟨⟨0, by omega⟩, by simp [c4Temporal, c4SnapEven]⟩
      · exact ⟨⟨0, by omega⟩, by simp [c4Temporal, c4SnapEven]⟩
      · exact ⟨⟨1, by omega⟩, by simp [c4Temporal, c4SnapOdd]⟩
      · exact ⟨⟨0, by omega⟩, by simp [c4Temporal, c4SnapEven]⟩
  have hconn : (c4Temporal T).IsAlwaysConnected := by
    rw [TemporalGraph.isAlwaysConnected_iff]
    intro t
    have h01 : c4SnapEven.Adj 0 1 := by simp [c4SnapEven]
    have h12 : c4SnapEven.Adj 1 2 := by simp [c4SnapEven]
    have h23 : c4SnapEven.Adj 2 3 := by simp [c4SnapEven]
    have h12' : c4SnapOdd.Adj 1 2 := by simp [c4SnapOdd]
    have h23' : c4SnapOdd.Adj 2 3 := by simp [c4SnapOdd]
    have h30' : c4SnapOdd.Adj 3 0 := by simp [c4SnapOdd]
    dsimp only [c4Temporal]
    split_ifs
    · refine ⟨fun u v ↦ ?_⟩
      have h0 : ∀ w : Fin 4, c4SnapEven.Reachable 0 w := fun w ↦ by
        fin_cases w
        · exact SimpleGraph.Reachable.refl 0
        · exact h01.reachable
        · exact h01.reachable.trans h12.reachable
        · exact (h01.reachable.trans h12.reachable).trans h23.reachable
      exact (h0 u).symm.trans (h0 v)
    · refine ⟨fun u v ↦ ?_⟩
      have h1 : ∀ w : Fin 4, c4SnapOdd.Reachable 1 w := fun w ↦ by
        fin_cases w
        · exact (h12'.reachable.trans h23'.reachable).trans h30'.reachable
        · exact SimpleGraph.Reachable.refl 1
        · exact h12'.reachable
        · exact h12'.reachable.trans h23'.reachable
      exact (h1 u).symm.trans (h1 v)
  let D : RBDivision (c4Temporal T).underlying 2 2 :=
    { sep := {0, 2}
      regions := {{1}, {3}}
      disjoint_sep := by
        intro R hR
        simp only [Finset.mem_insert, Finset.mem_singleton] at hR
        rcases hR with rfl | rfl <;> decide
      pairwise_disjoint := by
        intro R₁ h₁ R₂ h₂ hne
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
        rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
        · exact absurd rfl hne
        · decide
        · decide
        · exact absurd rfl hne
      cover := by
        intro v hv
        fin_cases v
        · exact absurd (by simp) hv
        · exact ⟨{1}, by simp, by simp⟩
        · exact absurd (by simp) hv
        · exact ⟨{3}, by simp, by simp⟩
      card_region_le := by
        intro R hR
        simp only [Finset.mem_insert, Finset.mem_singleton] at hR
        rcases hR with rfl | rfl <;> decide
      card_boundary_le := by
        intro R hR
        exact (Finset.card_le_card (regionBoundary_subset _ _ _)).trans (by decide)
      no_cross_edges := by
        intro R₁ h₁ R₂ h₂ hne u hu v hv hadj
        rw [hU] at hadj
        simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
        rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
        · exact absurd rfl hne
        · simp only [Finset.mem_singleton] at hu hv; subst hu; subst hv; simp [c4Graph] at hadj
        · simp only [Finset.mem_singleton] at hu hv; subst hu; subst hv; simp [c4Graph] at hadj
        · exact absurd rfl hne }
  refine ⟨c4Temporal T, D, hconn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    have hadj : (c4Temporal T ⟨0, by omega⟩).Adj 0 1 := by
      simp [c4Temporal, c4SnapEven]
    rw [heq] at hadj
    simp [c4Temporal, c4SnapOdd] at hadj
  · intro hbot
    rw [hU] at hbot
    have hadj : c4Graph.Adj 0 1 := by simp [c4Graph]
    rw [hbot] at hadj; exact hadj
  · intro htop
    rw [hU] at htop
    have hadj : c4Graph.Adj 0 2 := by rw [htop]; decide
    simp [c4Graph] at hadj
  · rw [hU]; exact c4Graph_isOuterplanar
  · by_contra h0
    have htw0 : (c4Temporal T).underlying.treewidth = 0 := by omega
    have hbot := SimpleGraph.treewidth_eq_zero_iff.mp htw0
    rw [hU] at hbot
    have hadj : c4Graph.Adj 0 1 := by simp [c4Graph]
    rw [hbot] at hadj; exact hadj
  · rw [hU]; exact treewidth_le_two_of_isOuterplanar c4Graph_isOuterplanar
  · rw [RBDivision.isStrict_iff]
    have hreg : D.regions.card = 2 := by dsimp [D]; decide
    have hsep : D.sep.card = 2 := by dsimp [D]; decide
    rw [hreg, hsep, Fintype.card_fin]
    constructor <;> norm_num

end OuterplanarTreewidthWitness

section GridWitness

/-- Even comb spanning tree of `gridGraph 2 4`: top row `(0, j)-(0, j+1)` plus all vertical
rungs `(0, j)-(1, j)`. -/
private def gridSnapEven : SimpleGraph (Fin 2 × Fin 4) where
  Adj u v :=
    (u.1 = 0 ∧ v.1 = 0 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
    (u.1 ≠ v.1 ∧ u.2 = v.2)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1, h3.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨_, _, h | h⟩ | ⟨h, _⟩ <;> [omega; omega; exact h rfl]⟩

/-- Odd comb spanning tree of `gridGraph 2 4`: bottom row `(1, j)-(1, j+1)` plus all vertical
rungs `(0, j)-(1, j)`. -/
private def gridSnapOdd : SimpleGraph (Fin 2 × Fin 4) where
  Adj u v :=
    (u.1 = 1 ∧ v.1 = 1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
    (u.1 ≠ v.1 ∧ u.2 = v.2)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1, h3.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨_, _, h | h⟩ | ⟨h, _⟩ <;> [omega; omega; exact h rfl]⟩

/-- Time-varying always-connected temporal `2 × 4` grid graph. -/
private def gridTemporal (T : ℕ) : TemporalGraph (Fin 2 × Fin 4) T :=
  fun t ↦ if t.val % 2 = 0 then gridSnapEven else gridSnapOdd

/-- Non-degenerate joint witness for `grid_exploration` and `grid_exploration_const_m`: for every
lifetime `T ≥ 2`, there exists a time-varying always-connected temporal graph `G` on
`Fin 2 × Fin 4` whose underlying graph equals `gridGraph 2 4` (hence `≠ ⊥`, `≠ ⊤`, `avgDegree ≥ 1`)
with distinct snapshots `0` and `1`. -/
theorem witness_grid_temporal (T : ℕ) (hT : 2 ≤ T) :
    ∃ G : TemporalGraph (Fin 2 × Fin 4) T,
      G.underlying = gridGraph 2 4 ∧
      G.IsAlwaysConnected ∧
      G ⟨0, by omega⟩ ≠ G ⟨1, by omega⟩ ∧
      G.underlying ≠ ⊥ ∧ G.underlying ≠ ⊤ ∧
      1 ≤ G.avgDegree := by
  have hU : (gridTemporal T).underlying = gridGraph 2 4 := by
    ext u v
    rw [TemporalGraph.underlying_adj_iff, gridGraph_adj]
    constructor
    · rintro ⟨t, ht⟩
      dsimp only [gridTemporal] at ht
      split_ifs at ht
      · rcases ht with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h1.trans h2.symm, h3⟩
        · exact Or.inl ⟨by have := u.1.isLt; have := v.1.isLt; omega, h2⟩
      · rcases ht with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h1.trans h2.symm, h3⟩
        · exact Or.inl ⟨by have := u.1.isLt; have := v.1.isLt; omega, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨⟨0, by omega⟩, by
          simp only [gridTemporal, Nat.zero_mod, ↓reduceIte]
          exact Or.inr ⟨by intro heq; rw [heq] at h1; omega, h2⟩⟩
      · rcases (show u.1.val = 0 ∨ u.1.val = 1 by have := u.1.isLt; omega) with hu0 | hu1
        · have hu0' : u.1 = 0 := Fin.ext hu0
          exact ⟨⟨0, by omega⟩, by
            simp only [gridTemporal, Nat.zero_mod, ↓reduceIte]
            exact Or.inl ⟨hu0', h1.symm.trans hu0', h2⟩⟩
        · have hu1' : u.1 = 1 := Fin.ext hu1
          exact ⟨⟨1, by omega⟩, by
            simp only [gridTemporal, Nat.one_mod, one_ne_zero, ↓reduceIte]
            exact Or.inl ⟨hu1', h1.symm.trans hu1', h2⟩⟩
  have hconn : (gridTemporal T).IsAlwaysConnected := by
    rw [TemporalGraph.isAlwaysConnected_iff]
    intro t
    dsimp only [gridTemporal]
    split_ifs
    · refine ⟨fun u v ↦ ?_⟩
      have h01 : gridSnapEven.Adj (0, 0) (0, 1) := Or.inl ⟨rfl, rfl, Or.inl rfl⟩
      have h12 : gridSnapEven.Adj (0, 1) (0, 2) := Or.inl ⟨rfl, rfl, Or.inl rfl⟩
      have h23 : gridSnapEven.Adj (0, 2) (0, 3) := Or.inl ⟨rfl, rfl, Or.inl rfl⟩
      have h0 : ∀ w : Fin 2 × Fin 4, gridSnapEven.Reachable (0, 0) w := by
        have htop : ∀ j : Fin 4, gridSnapEven.Reachable (0, 0) (0, j) := fun j ↦ by
          fin_cases j
          · exact SimpleGraph.Reachable.refl _
          · exact h01.reachable
          · exact h01.reachable.trans h12.reachable
          · exact (h01.reachable.trans h12.reachable).trans h23.reachable
        intro ⟨i, j⟩
        fin_cases i
        · exact htop j
        · exact (htop j).trans (SimpleGraph.Adj.reachable (Or.inr ⟨by simp, rfl⟩))
      exact (h0 u).symm.trans (h0 v)
    · refine ⟨fun u v ↦ ?_⟩
      have h01 : gridSnapOdd.Adj (1, 0) (1, 1) := Or.inl ⟨rfl, rfl, Or.inl rfl⟩
      have h12 : gridSnapOdd.Adj (1, 1) (1, 2) := Or.inl ⟨rfl, rfl, Or.inl rfl⟩
      have h23 : gridSnapOdd.Adj (1, 2) (1, 3) := Or.inl ⟨rfl, rfl, Or.inl rfl⟩
      have h1 : ∀ w : Fin 2 × Fin 4, gridSnapOdd.Reachable (1, 0) w := by
        have hbot : ∀ j : Fin 4, gridSnapOdd.Reachable (1, 0) (1, j) := fun j ↦ by
          fin_cases j
          · exact SimpleGraph.Reachable.refl _
          · exact h01.reachable
          · exact h01.reachable.trans h12.reachable
          · exact (h01.reachable.trans h12.reachable).trans h23.reachable
        intro ⟨i, j⟩
        fin_cases i
        · exact (hbot j).trans (SimpleGraph.Adj.reachable (Or.inr ⟨by simp, rfl⟩))
        · exact hbot j
      exact (h1 u).symm.trans (h1 v)
  refine ⟨gridTemporal T, hU, hconn, ?_, ?_, ?_, ?_⟩
  · intro heq
    have hadj : (gridTemporal T ⟨0, by omega⟩).Adj (0, 0) (0, 1) := by
      simp [gridTemporal, gridSnapEven]
    rw [heq] at hadj
    simp [gridTemporal, gridSnapOdd] at hadj
  · intro hbot
    rw [hU] at hbot
    have hadj : (gridGraph 2 4).Adj (0, 0) (0, 1) := by
      rw [gridGraph_adj]; exact Or.inr ⟨rfl, Or.inl rfl⟩
    rw [hbot] at hadj; exact hadj
  · intro htop
    rw [hU] at htop
    have hadj : (gridGraph 2 4).Adj (0, 0) (1, 1) := by rw [htop]; decide
    rw [gridGraph_adj] at hadj
    rcases hadj with ⟨_, h⟩ | ⟨h, _⟩ <;> simp at h
  · exact hconn.one_le_avgDegree (by omega) (by decide)

end GridWitness

section IntervalWitness

/-- Alternating temporal graph on `Fin 27`: even snapshots are `SimpleGraph.pathGraph 27` and odd
snapshots are `squaredPathGraph 27`, so the underlying graph is `squaredPathGraph 27`. -/
private def intervalTemporal (T : ℕ) : TemporalGraph (Fin 27) T :=
  fun t ↦ if t.val % 2 = 0 then SimpleGraph.pathGraph 27 else squaredPathGraph 27

private lemma pathGraph27_le_squaredPathGraph27 :
    SimpleGraph.pathGraph 27 ≤ squaredPathGraph 27 := by
  intro u v h
  rw [SimpleGraph.pathGraph_adj] at h
  rw [squaredPathGraph_adj]
  refine ⟨?_, ?_, ?_⟩
  · intro heq; rw [heq] at h; omega
  · omega
  · omega

/-- Non-degenerate joint witness for `exists_interval_clique_threshold`,
`exists_strictDivision_intervalGraph`, and `intervalGraph_exploration`: for every lifetime `T ≥ 2`,
there exists a time-varying always-connected temporal interval graph `G` on `Fin 27` whose
underlying graph equals `squaredPathGraph 27` (`n^(2/3) = 9`, maximal clique sizes all `3`,
threshold `k = 3`, `∑_{i < 3} χ_i = 9 ≤ 9 < 12 = ∑_{i ≤ 3} χ_i`), with distinct snapshots `0` and
`1` and `G.underlying ≠ ⊥`, `G.underlying ≠ ⊤`. -/
theorem witness_interval_temporal (T : ℕ) (hT : 2 ≤ T) :
    ∃ (G : TemporalGraph (Fin 27) T)
      (e : Fin (maximalCliques G.underlying).card ≃ {C // C ∈ maximalCliques G.underlying})
      (k : ℕ) (_hk1 : 1 ≤ k) (_hkp : k < (maximalCliques G.underlying).card),
      Antitone (fun i ↦ (e i).val.card) ∧
      G.IsAlwaysConnected ∧
      PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph G.underlying ∧
      G ⟨0, by omega⟩ ≠ G ⟨1, by omega⟩ ∧
      G.underlying ≠ ⊥ ∧ G.underlying ≠ ⊤ ∧
      ((e ⟨0, by omega⟩).val.card : ℝ) < (Fintype.card (Fin 27) : ℝ) ^ ((2 : ℝ) / 3) ∧
      (∑ i ∈ Finset.univ.filter
          (fun i : Fin (maximalCliques G.underlying).card ↦ i.val < k),
        ((e i).val.card : ℝ)) ≤ (Fintype.card (Fin 27) : ℝ) ^ ((2 : ℝ) / 3) ∧
      (Fintype.card (Fin 27) : ℝ) ^ ((2 : ℝ) / 3) <
        (∑ i ∈ Finset.univ.filter
            (fun i : Fin (maximalCliques G.underlying).card ↦ i.val ≤ k),
          ((e i).val.card : ℝ)) := by
  classical
  have hU : (intervalTemporal T).underlying = squaredPathGraph 27 := by
    ext u v
    rw [TemporalGraph.underlying_adj_iff]
    constructor
    · rintro ⟨t, ht⟩
      dsimp only [intervalTemporal] at ht
      split_ifs at ht
      · exact pathGraph27_le_squaredPathGraph27 ht
      · exact ht
    · intro h
      exact ⟨⟨1, by omega⟩, by simp [intervalTemporal, h]⟩
  have hconn : (intervalTemporal T).IsAlwaysConnected := by
    rw [TemporalGraph.isAlwaysConnected_iff]
    intro t
    have hpath : (SimpleGraph.pathGraph 27).Connected :=
      SimpleGraph.connected_pathGraph.mpr (by omega)
    dsimp only [intervalTemporal]
    split_ifs
    · exact hpath
    · exact hpath.mono pathGraph27_le_squaredPathGraph27
  obtain ⟨e, hanti⟩ := exists_antitone_maximalCliques_equiv (intervalTemporal T).underlying
  have hcard3 : ∀ i : Fin (maximalCliques (intervalTemporal T).underlying).card,
      (e i).val.card = 3 := by
    intro i
    have hmem : (e i).val ∈ maximalCliques (squaredPathGraph 27) := by
      rw [← hU]; exact (e i).property
    exact card_eq_three_of_mem_maximalCliques_squaredPathGraph (by omega) hmem
  have hpos : 0 < (maximalCliques (intervalTemporal T).underlying).card := by
    have hcl : (intervalTemporal T).underlying.IsClique (({(0 : Fin 27)} : Finset (Fin 27)) :
        Set (Fin 27)) := by
      simp [SimpleGraph.IsClique]
    obtain ⟨C, hC, _⟩ := exists_maximalClique_superset hcl
    exact Finset.card_pos.mpr ⟨C, hC⟩
  have h27rpow : ((Fintype.card (Fin 27) : ℕ) : ℝ) ^ ((2 : ℝ) / 3) = 9 := by
    rw [Fintype.card_fin]
    have h27 : ((27 : ℕ) : ℝ) = (3 : ℝ) ^ (3 : ℝ) := by norm_num
    rw [h27, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hmax : ((e ⟨0, hpos⟩).val.card : ℝ) < (Fintype.card (Fin 27) : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [hcard3, h27rpow]
    norm_num
  obtain ⟨k, hk1, hkp, hsum_le, hsum_gt⟩ :=
    exists_interval_clique_threshold (intervalTemporal T).underlying (by decide) e hpos hmax
  refine ⟨intervalTemporal T, e, k, hk1, hkp, hanti, hconn, ?_, ?_, ?_, ?_, hmax, hsum_le,
    hsum_gt⟩
  · rw [hU]; exact isIntervalGraph_squaredPathGraph 27
  · intro heq
    have hadj : (intervalTemporal T ⟨1, by omega⟩).Adj 0 2 := by
      simp only [intervalTemporal, Nat.one_mod, one_ne_zero, ↓reduceIte, squaredPathGraph_adj]
      decide
    rw [← heq] at hadj
    simp [intervalTemporal, SimpleGraph.pathGraph_adj] at hadj
  · intro hbot
    rw [hU] at hbot
    have hadj : (squaredPathGraph 27).Adj 0 1 := by rw [squaredPathGraph_adj]; decide
    rw [hbot] at hadj; exact hadj
  · intro htop
    rw [hU] at htop
    have hadj : (squaredPathGraph 27).Adj 0 10 := by rw [htop]; decide
    rw [squaredPathGraph_adj] at hadj
    omega

end IntervalWitness

end Papers.arxiv_2602_19657
end
