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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exploration via Strict `(r, b)`-Divisions (Section 4)

This module formalizes Section 4 (`main.tex:381-412`) of *"Exploration of Always $S$-Connected
Temporal Graphs"* (`arXiv:2602.19657v1`):

* `regionBoundary`, `RBDivision`, and `RBDivision.IsStrict` — `(r, b)`-divisions and strict
  `(r, b)`-divisions (`main.tex:383-391`).
* `exploration_of_strictDivision_multi_agent_sharp` and `exploration_of_strictDivision_multi_agent`
  — Theorem `thm:R_B_devision` (`main.tex:393-403`): exploring any always-connected temporal graph
  whose underlying graph admits a strict `(r, b)`-division with `b` agents.
* `exploration_of_strictDivision_single_agent_sharp`, `exploration_of_strictDivision_single_agent`,
  and `exploration_of_strictDivision_single_agent_literal` — Theorem `thm:r_b_one_agent`
  (`main.tex:405-412`): single-agent exploration from strict `(r, b)`-divisions via Lemma 2.2.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_19657

universe u

section RBDivisionDef

variable {V : Type u}

/-- The boundary of a region `R ⊆ V` inside a separator `S ⊆ V` with respect to a graph `G`:
the vertices in `S` adjacent in `G` to at least one vertex of `R` (`main.tex:387`). -/
@[nolint defsWithUnderscore] noncomputable def regionBoundary
    (G : SimpleGraph V) (S R : Finset V) : Finset V :=
  let _ := Classical.decRel G.Adj
  S.filter fun s ↦ ∃ v ∈ R, G.Adj v s

/-- Membership characterization for `regionBoundary`. -/
theorem mem_regionBoundary_iff {G : SimpleGraph V} {S R : Finset V} {s : V} :
    s ∈ regionBoundary G S R ↔ s ∈ S ∧ ∃ v ∈ R, G.Adj v s := by
  classical
  unfold regionBoundary
  simp

/-- The boundary of a region is a subset of the separator. -/
theorem regionBoundary_subset (G : SimpleGraph V) (S R : Finset V) :
    regionBoundary G S R ⊆ S := by
  intro s hs
  exact (mem_regionBoundary_iff.mp hs).1

/-- Monotonicity of `regionBoundary` under subgraph inclusion. -/
theorem regionBoundary_mono {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) (S R : Finset V) :
    regionBoundary G₁ S R ⊆ regionBoundary G₂ S R := by
  intro s hs
  rw [mem_regionBoundary_iff] at hs ⊢
  obtain ⟨hsS, v, hvR, hadj⟩ := hs
  exact ⟨hsS, v, hvR, h hadj⟩

/-- Definition (`(r, b)`-Division of Graphs, `main.tex:383-391`):
a separator `sep ⊆ V` together with pairwise disjoint regions `regions` partitioning `V \ sep` such
that every region has size at most `r`, has at most `b` boundary vertices in `sep`, and there are
no edges between distinct regions. -/
@[ext]
structure RBDivision (G : SimpleGraph V) (r b : ℕ) where
  /-- The separator vertex set `S ⊆ V`. -/
  sep : Finset V
  /-- Pairwise disjoint regions partitioning `V \ sep`. -/
  regions : Finset (Finset V)
  /-- Every region is disjoint from the separator. -/
  disjoint_sep : ∀ R ∈ regions, Disjoint R sep
  /-- Distinct regions are pairwise disjoint. -/
  pairwise_disjoint : (regions : Set (Finset V)).PairwiseDisjoint id
  /-- Every vertex outside the separator belongs to some region. -/
  cover : ∀ v : V, v ∉ sep → ∃ R ∈ regions, v ∈ R
  /-- Each region contains at most `r` vertices. -/
  card_region_le : ∀ R ∈ regions, R.card ≤ r
  /-- Each region has at most `b` boundary vertices in `sep`. -/
  card_boundary_le : ∀ R ∈ regions, (regionBoundary G sep R).card ≤ b
  /-- No edge connects vertices in distinct regions. -/
  no_cross_edges : ∀ R₁ ∈ regions, ∀ R₂ ∈ regions, R₁ ≠ R₂ →
    ∀ u ∈ R₁, ∀ v ∈ R₂, ¬ G.Adj u v
attribute [nolint defsWithUnderscore] RBDivision.sep RBDivision.regions

namespace RBDivision

/-- Every edge incident to a vertex in a region `R ∈ D.regions` has its other endpoint in
`R ∪ regionBoundary G D.sep R`. -/
theorem adj_mem_union_boundary [DecidableEq V] {G : SimpleGraph V} {r b : ℕ} (D : RBDivision G r b)
    {R : Finset V} (hR : R ∈ D.regions) {u v : V} (hu : u ∈ R) (hadj : G.Adj u v) :
    v ∈ R ∪ regionBoundary G D.sep R := by
  by_cases hvS : v ∈ D.sep
  · exact Finset.mem_union_right _ (mem_regionBoundary_iff.mpr ⟨hvS, u, hu, hadj⟩)
  · obtain ⟨R', hR', hvR'⟩ := D.cover v hvS
    by_cases hEq : R = R'
    · exact Finset.mem_union_left _ (hEq ▸ hvR')
    · exact absurd hadj (D.no_cross_edges R hR R' hR' hEq u hu v hvR')

/-- An `(r, b)`-division of `G₂` restricts directly to an `(r, b)`-division of any subgraph
`G₁ ≤ G₂`. -/
@[nolint defsWithUnderscore] def ofLe {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {r b : ℕ}
    (D : RBDivision G₂ r b) : RBDivision G₁ r b where
  sep := D.sep
  regions := D.regions
  disjoint_sep := D.disjoint_sep
  pairwise_disjoint := D.pairwise_disjoint
  cover := D.cover
  card_region_le := D.card_region_le
  card_boundary_le := fun R hR ↦
    (Finset.card_le_card (regionBoundary_mono hle D.sep R)).trans (D.card_boundary_le R hR)
  no_cross_edges := fun R₁ hR₁ R₂ hR₂ hne u hu v hv hadj ↦
    D.no_cross_edges R₁ hR₁ R₂ hR₂ hne u hu v hv (hle hadj)

@[simp]
theorem ofLe_sep {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {r b : ℕ} (D : RBDivision G₂ r b) :
    (D.ofLe hle).sep = D.sep := by unfold ofLe; exact (rfl : D.sep = D.sep)

@[simp]
theorem ofLe_regions {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {r b : ℕ} (D : RBDivision G₂ r b) :
    (D.ofLe hle).regions = D.regions := by unfold ofLe; exact (rfl : D.regions = D.regions)

/-- Strictness of an `(r, b)`-division with constant `c`: the number of regions is at most
`c * n / r`, and the separator size is at most `c * (n / r) * b` (as implied when every separator
vertex is a boundary vertex of some region, preventing degenerate `S = V` divisions; see
`README.md`, Formalization Notes). -/
@[nolint defsWithUnderscore] def IsStrict [Fintype V] {G : SimpleGraph V} {r b : ℕ}
    (D : RBDivision G r b) (c : ℝ) : Prop :=
  (D.regions.card : ℝ) ≤ c * (Fintype.card V : ℝ) / (r : ℝ) ∧
  (D.sep.card : ℝ) ≤ c * (Fintype.card V : ℝ) / (r : ℝ) * (b : ℝ)

/-- Characterization of `RBDivision.IsStrict`. -/
theorem isStrict_iff [Fintype V] {G : SimpleGraph V} {r b : ℕ} (D : RBDivision G r b) (c : ℝ) :
    D.IsStrict c ↔
      (D.regions.card : ℝ) ≤ c * (Fintype.card V : ℝ) / (r : ℝ) ∧
      (D.sep.card : ℝ) ≤ c * (Fintype.card V : ℝ) / (r : ℝ) * (b : ℝ) := by rfl

/-- Strictness is preserved under subgraph restriction. -/
theorem IsStrict.ofLe [Fintype V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {r b : ℕ}
    {D : RBDivision G₂ r b} {c : ℝ} (h : D.IsStrict c) : (D.ofLe hle).IsStrict c := h

/-- Whenever every separator vertex is a boundary vertex of some region, the region-count bound
`|regions| ≤ c * n / r` automatically implies the separator-size bound `|sep| ≤ c * (n / r) * b`
(`main.tex:383-391`). -/
theorem sep_card_le_of_subset_biUnion_boundary [Fintype V] {G : SimpleGraph V}
    {r b : ℕ} (D : RBDivision G r b) {c : ℝ}
    (hreg : (D.regions.card : ℝ) ≤ c * (Fintype.card V : ℝ) / (r : ℝ))
    (hbdry : ∀ s ∈ D.sep, ∃ R ∈ D.regions, s ∈ regionBoundary G D.sep R) :
    (D.sep.card : ℝ) ≤ c * (Fintype.card V : ℝ) / (r : ℝ) * (b : ℝ) := by
  classical
  exact (show (D.sep.card : ℝ) ≤ (D.regions.card : ℝ) * (b : ℝ) from by
    exact_mod_cast (Finset.card_le_card fun s hs ↦ Finset.mem_biUnion.mpr (hbdry s hs)).trans
      (Finset.card_biUnion_le.trans
        ((Finset.sum_le_sum fun R hR ↦ D.card_boundary_le R hR).trans (by simp)))).trans
    (mul_le_mul_of_nonneg_right hreg (Nat.cast_nonneg b))

/-- Without the separator-size bound in `IsStrict`, every finite graph admits the degenerate
`(r, b)`-division `sep = Finset.univ`, `regions = ∅` with `|regions| = 0 ≤ c * n / r`. -/
@[nolint defsWithUnderscore] def degenerateUniv [Fintype V] (G : SimpleGraph V) (r b : ℕ) :
    RBDivision G r b where
  sep := Finset.univ
  regions := ∅
  disjoint_sep := by simp
  pairwise_disjoint := by simp
  cover := fun v hv ↦ absurd (Finset.mem_univ v) hv
  card_region_le := by simp
  card_boundary_le := by simp
  no_cross_edges := by simp

@[simp]
theorem degenerateUniv_regions [Fintype V] (G : SimpleGraph V) (r b : ℕ) :
    (degenerateUniv G r b).regions = ∅ := by
  unfold degenerateUniv; rfl

end RBDivision

end RBDivisionDef

section RegionCleanSubgraph

variable {V : Type u} [DecidableEq V]

/-- Region-cleaned temporal subgraph on `R ∪ B`: keeps all edges of `G t` between vertices in
`R ∪ B` except internal edges with both endpoints in `B`. Removing `B`-internal edges preserves
always `B`-connectivity while making edge sets pairwise disjoint across regions. -/
private def regionCleanGraph {T : ℕ} (G : TemporalGraph V T) (R B : Finset V) :
    TemporalGraph {x : V // x ∈ R ∪ B} T :=
  fun t ↦
    { Adj := fun x y ↦ (G t).Adj x.val y.val ∧ ¬ (x.val ∈ B ∧ y.val ∈ B)
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun ⟨hy, hx⟩ ↦ h.2 ⟨hx, hy⟩⟩⟩
      loopless := ⟨fun x h ↦ (G t).loopless.irrefl x.val h.1⟩ }

private lemma regionCleanGraph_le_induce {T : ℕ} (G : TemporalGraph V T) (R B : Finset V)
    (t : Fin T) : regionCleanGraph G R B t ≤ G.induce ((R ∪ B : Finset V) : Set V) t :=
  fun _ _ h ↦ h.1

/-- Lifting a temporal walk in `regionCleanGraph G R B` to a temporal walk in `G`. -/
private def liftRegionCleanWalk {T : ℕ} {G : TemporalGraph V T} {R B : Finset V}
    (w : TemporalWalk (regionCleanGraph G R B)) : TemporalWalk G :=
  TemporalWalk.liftInduce (G := G) (A := ((R ∪ B : Finset V) : Set V))
    (TemporalWalk.mapLe (regionCleanGraph_le_induce G R B) w)

private lemma mem_visited_liftRegionCleanWalk {T : ℕ} {G : TemporalGraph V T} {R B : Finset V}
    (w : TemporalWalk (regionCleanGraph G R B)) {x : {v : V // v ∈ R ∪ B}}
    (hx : x ∈ w.visited) : x.val ∈ (liftRegionCleanWalk w).visited := by
  unfold liftRegionCleanWalk
  rw [TemporalWalk.mem_visited_liftInduce_iff]
  refine ⟨Finset.mem_coe.mpr x.property, ?_⟩
  rw [TemporalWalk.mapLe_visited]
  exact hx

/-- If `G` is always connected, `R` and `B` are disjoint with `B` nonempty, and every edge of
`U(G)` leaving `R` lands in `R ∪ B`, then `regionCleanGraph G R B` is always `B`-connected. -/
private lemma isAlwaysSConnected_regionCleanGraph {T : ℕ} {G : TemporalGraph V T}
    {R B : Finset V} (hconn : G.IsAlwaysConnected) (hB : B.Nonempty)
    (hclosed : ∀ u ∈ R, ∀ v : V, G.underlying.Adj u v → v ∈ R ∪ B) :
    (regionCleanGraph G R B).IsAlwaysSConnected {x : {v : V // v ∈ R ∪ B} | x.val ∈ B} := by
  rw [TemporalGraph.isAlwaysConnected_iff] at hconn
  rw [TemporalGraph.isAlwaysSConnected_iff]
  intro t x
  by_cases hxB : x.val ∈ B
  · exact ⟨x, hxB, SimpleGraph.Reachable.refl x⟩
  · obtain ⟨s₀, hs₀⟩ := hB
    obtain ⟨p⟩ := (hconn t) x.val s₀
    have hstep : ∀ {a b : V} (q : (G t).Walk a b) (ha : a ∈ R ∪ B),
        b ∈ B →
        ∃ y : {v : V // v ∈ R ∪ B}, y.val ∈ B ∧
          (regionCleanGraph G R B t).Reachable y ⟨a, ha⟩ := by
      intro a b q
      induction q with
      | nil =>
        intro ha hb
        exact ⟨⟨_, ha⟩, hb, SimpleGraph.Reachable.refl _⟩
      | @cons a c b hac _ ih =>
        intro ha hb
        by_cases haB : a ∈ B
        · exact ⟨⟨a, ha⟩, haB, SimpleGraph.Reachable.refl _⟩
        · have haR : a ∈ R := by
            rcases Finset.mem_union.mp ha with h | h
            · exact h
            · exact absurd h haB
          have hc : c ∈ R ∪ B := hclosed a haR c (G.le_underlying t hac)
          obtain ⟨y, hyB, hyc⟩ := ih hc hb
          have hadj : (regionCleanGraph G R B t).Adj ⟨c, hc⟩ ⟨a, ha⟩ :=
            ⟨hac.symm, fun ⟨_, ha'⟩ ↦ haB ha'⟩
          exact ⟨y, hyB, hyc.trans hadj.reachable⟩
    exact hstep p x.property hs₀

/-- The sum of vertex degrees over all region-cleaned subgraphs of an `(r, b)`-division is at most
the sum of vertex degrees in `U(G)` (since cleaned region edge sets are pairwise disjoint). -/
private lemma sum_regionCleanGraph_degrees_le [Fintype V] {T r b : ℕ} (G : TemporalGraph V T)
    (D : RBDivision G.underlying r b)
    [DecidableRel G.underlying.Adj]
    [∀ R : Finset V,
      DecidableRel (regionCleanGraph G R (regionBoundary G.underlying D.sep R)).underlying.Adj] :
    (∑ R ∈ D.regions,
      ∑ x : {v : V // v ∈ R ∪ regionBoundary G.underlying D.sep R},
        (regionCleanGraph G R (regionBoundary G.underlying D.sep R)).underlying.degree x) ≤
    ∑ v : V, G.underlying.degree v := by
  classical
  let D_all : Finset (V × V) := Finset.univ.filter fun e ↦ G.underlying.Adj e.1 e.2
  have hD_all : D_all.card = ∑ v : V, G.underlying.degree v := by
    have hpart : D_all = Finset.univ.biUnion fun v : V ↦
        (G.underlying.neighborFinset v).map
          ⟨fun w ↦ (v, w), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
      ext ⟨v, w⟩
      simp only [D_all, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map, SimpleGraph.mem_neighborFinset]
      exact ⟨fun h ↦ ⟨v, w, h, rfl⟩, fun ⟨_, _, h, heq⟩ ↦ by cases heq; exact h⟩
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]
    · intro v₁ _ v₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
      simp only [Finset.mem_map] at hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := hp₁
      obtain ⟨_, _, heq⟩ := hp₂
      exact (Prod.mk.inj heq).1.symm
  let E_reg : Finset V → Finset (V × V) := fun R ↦
    let B := regionBoundary G.underlying D.sep R
    let G_R := regionCleanGraph G R B
    (Finset.univ : Finset ({v : V // v ∈ R ∪ B} × {v : V // v ∈ R ∪ B})).filter
      (fun p ↦ G_R.underlying.Adj p.1 p.2) |>.image fun p ↦ (p.1.val, p.2.val)
  have hE_card : ∀ R : Finset V,
      (E_reg R).card =
        ∑ x : {v : V // v ∈ R ∪ regionBoundary G.underlying D.sep R},
          (regionCleanGraph G R (regionBoundary G.underlying D.sep R)).underlying.degree x := by
    intro R
    let B := regionBoundary G.underlying D.sep R
    let G_R := regionCleanGraph G R B
    have hinj : Function.Injective (fun p : {v : V // v ∈ R ∪ B} × {v : V // v ∈ R ∪ B} ↦
        (p.1.val, p.2.val)) := by
      intro p₁ p₂ h
      exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2)
    rw [Finset.card_image_of_injective _ hinj]
    have hpart : (Finset.univ.filter fun p : {v : V // v ∈ R ∪ B} × {v : V // v ∈ R ∪ B} ↦
          G_R.underlying.Adj p.1 p.2) =
        Finset.univ.biUnion fun x : {v : V // v ∈ R ∪ B} ↦
          (G_R.underlying.neighborFinset x).map
            ⟨fun y ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map, SimpleGraph.mem_neighborFinset]
      exact ⟨fun h ↦ ⟨x, y, h, rfl⟩, fun ⟨_, _, h, heq⟩ ↦ by cases heq; exact h⟩
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]
    · intro x₁ _ x₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
      simp only [Finset.mem_map] at hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := hp₁
      obtain ⟨_, _, heq⟩ := hp₂
      exact (Prod.mk.inj heq).1.symm
  have hE_mem : ∀ R : Finset V, ∀ e ∈ E_reg R,
      G.underlying.Adj e.1 e.2 ∧ (e.1 ∈ R ∨ e.2 ∈ R) := by
    intro R e he
    simp only [E_reg, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨⟨x, y⟩, hadj, rfl⟩ := he
    rw [TemporalGraph.underlying_adj_iff] at hadj
    obtain ⟨t, ht_adj, hnotB⟩ := hadj
    refine ⟨G.le_underlying t ht_adj, ?_⟩
    by_cases hxR : x.val ∈ R
    · exact Or.inl hxR
    · by_cases hyR : y.val ∈ R
      · exact Or.inr hyR
      · exfalso
        have hxB : x.val ∈ regionBoundary G.underlying D.sep R :=
          (Finset.mem_union.mp x.property).resolve_left hxR
        have hyB : y.val ∈ regionBoundary G.underlying D.sep R :=
          (Finset.mem_union.mp y.property).resolve_left hyR
        exact hnotB ⟨hxB, hyB⟩
  have hsub_all : D.regions.biUnion E_reg ⊆ D_all := by
    intro e he
    obtain ⟨R, _, heR⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hE_mem R e heR).1⟩
  have hdisj_E : (D.regions : Set (Finset V)).PairwiseDisjoint E_reg := by
    intro R₁ hR₁ R₂ hR₂ hne
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    obtain ⟨hadj, h1⟩ := hE_mem R₁ e he₁
    obtain ⟨_, h2⟩ := hE_mem R₂ e he₂
    have hdisjR : Disjoint R₁ R₂ := D.pairwise_disjoint hR₁ hR₂ hne
    rcases h1 with hu₁ | hv₁ <;> rcases h2 with hu₂ | hv₂
    · exact Finset.disjoint_left.mp hdisjR hu₁ hu₂
    · exact D.no_cross_edges R₁ hR₁ R₂ hR₂ hne e.1 hu₁ e.2 hv₂ hadj
    · exact D.no_cross_edges R₂ hR₂ R₁ hR₁ hne.symm e.1 hu₂ e.2 hv₁ hadj
    · exact Finset.disjoint_left.mp hdisjR hv₁ hv₂
  calc (∑ R ∈ D.regions,
        ∑ x : {v : V // v ∈ R ∪ regionBoundary G.underlying D.sep R},
          (regionCleanGraph G R (regionBoundary G.underlying D.sep R)).underlying.degree x)
      = ∑ R ∈ D.regions, (E_reg R).card :=
          Finset.sum_congr rfl fun R _ ↦ (hE_card R).symm
    _ = (D.regions.biUnion E_reg).card := (Finset.card_biUnion hdisj_E).symm
    _ ≤ D_all.card := Finset.card_le_card hsub_all
    _ = ∑ v : V, G.underlying.degree v := hD_all

end RegionCleanSubgraph

section RegionExploration

variable {V : Type u}

/-- Chaining a list of multi-agent exploration tasks in an always-connected temporal graph:
between consecutive tasks, all `b` agents independently walk to their next start positions in
`n` snapshots via Lemma 2.1 (`hasTemporalWalk_of_le`). -/
private lemma chain_multi_agent_tasks [Fintype V] [Nonempty V] {T b : ℕ}
    {G : TemporalGraph V T} (hconn : G.IsAlwaysConnected)
    (tasks : List (ℕ × Set V))
    (htasks : ∀ p ∈ tasks, ∀ (a : ℕ) (ha : a + p.1 ≤ T),
      ∃ walks : Fin b → TemporalWalk (G.slice a p.1 ha),
        ∀ v ∈ p.2, ∃ j : Fin b, v ∈ (walks j).visited)
    (hbudget : (tasks.map Prod.fst).sum + tasks.length * Fintype.card V ≤ T) :
    ∃ walks : Fin b → TemporalWalk G,
      ∀ p ∈ tasks, ∀ v ∈ p.2, ∃ j : Fin b, v ∈ (walks j).visited := by
  induction tasks generalizing T with
  | nil =>
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact ⟨fun _ ↦ TemporalWalk.stay G v₀, by simp⟩
  | cons p rest ih =>
    set n := Fintype.card V
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hbudget
    have hmul : (rest.length + 1) * n = rest.length * n + n := by ring
    have hlen_le : p.1 ≤ T := by omega
    have hstep_le : p.1 + n ≤ T := by omega
    -- Run task `p` on `[0, p.1)`.
    obtain ⟨w1, hcov1⟩ := htasks p (List.mem_cons_self ..) 0 (by omega)
    -- Run `rest` on `[p.1 + n, T)`.
    have hrest_tasks : ∀ q ∈ rest, ∀ (a : ℕ) (ha : a + q.1 ≤ T - (p.1 + n)),
        ∃ walks : Fin b →
          TemporalWalk ((G.slice (p.1 + n) (T - (p.1 + n)) (by omega)).slice a q.1 ha),
          ∀ v ∈ q.2, ∃ j : Fin b, v ∈ (walks j).visited := by
      intro q hq a ha
      obtain ⟨wq, hcovq⟩ := htasks q (List.mem_cons_of_mem p hq) (p.1 + n + a) (by omega)
      refine ⟨fun j ↦ TemporalWalk.mapLe (fun i ↦ by
        simp only [TemporalGraph.slice_apply]
        have heq : (⟨p.1 + n + a + i.val, by omega⟩ : Fin T) =
            ⟨p.1 + n + (a + i.val), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]) (wq j), fun v hv ↦ ?_⟩
      obtain ⟨j, hj⟩ := hcovq v hv
      exact ⟨j, by rw [TemporalWalk.mapLe_visited]; exact hj⟩
    have hrest_budget : (rest.map Prod.fst).sum + rest.length * Fintype.card V ≤ T - (p.1 + n) := by
      change (rest.map Prod.fst).sum + rest.length * n ≤ T - (p.1 + n)
      omega
    obtain ⟨w2, hcov2⟩ :=
      ih (hconn.slice (p.1 + n) (T - (p.1 + n)) (by omega)) hrest_tasks hrest_budget
    -- Connect `(w1 j).finish` to `(w2 j).start` across `[p.1, p.1 + n)` via Lemma 2.1.
    have hbridge : ∀ j : Fin b,
        ∃ wb : TemporalWalk (G.slice p.1 n (by omega)),
          wb.start = (w1 j).finish ∧ wb.finish = (w2 j).start := by
      intro j
      have hhw := (hconn.slice p.1 n (by omega)).hasTemporalWalk_of_le (by omega)
        (w1 j).finish (w2 j).start
      rw [TemporalGraph.hasTemporalWalk_iff] at hhw
      exact hhw
    choose wb hwb_s hwb_f using hbridge
    have hle1 : ∀ i : Fin p.1, G.slice 0 p.1 (by omega) i ≤
        (G.slice 0 (p.1 + n) (by omega)).slice 0 p.1 (by omega) i := fun i ↦ by
      simp [TemporalGraph.slice_apply]
    have hleb : ∀ i : Fin n, G.slice p.1 n (by omega) i ≤
        (G.slice 0 (p.1 + n) (by omega)).slice p.1 n (by omega) i := fun i ↦ by
      simp [TemporalGraph.slice_apply]
    have hle1b : ∀ i : Fin (p.1 + n), G.slice 0 (p.1 + n) (by omega) i ≤
        (G.slice 0 ((p.1 + n) + (T - (p.1 + n))) (by omega)).slice 0 (p.1 + n) (by omega) i :=
      fun i ↦ by simp [TemporalGraph.slice_apply]
    have hle2 : ∀ i : Fin (T - (p.1 + n)), G.slice (p.1 + n) (T - (p.1 + n)) (by omega) i ≤
        (G.slice 0 ((p.1 + n) + (T - (p.1 + n))) (by omega)).slice (p.1 + n) (T - (p.1 + n))
          (by omega) i := fun i ↦ by
      simp [TemporalGraph.slice_apply]
    -- Concatenate `w1 j`, `wb j`, `w2 j` into a full walk on `G`.
    let wcat : Fin b → TemporalWalk G := fun j ↦
      let w1' := TemporalWalk.mapLe hle1 (w1 j)
      let wb' := TemporalWalk.mapLe hleb (wb j)
      have hm1 : w1'.finish = wb'.start :=
        (TemporalWalk.mapLe_finish hle1 (w1 j)).trans
          ((hwb_s j).symm.trans (TemporalWalk.mapLe_start hleb (wb j)).symm)
      let w1b := TemporalWalk.append w1' wb' hm1
      let w1b' := TemporalWalk.mapLe hle1b w1b
      let w2' := TemporalWalk.mapLe hle2 (w2 j)
      have hm2 : w1b'.finish = w2'.start := by
        dsimp [w1b', w1b, wb', w2']
        rw [TemporalWalk.mapLe_finish, TemporalWalk.append_finish, TemporalWalk.mapLe_finish,
          TemporalWalk.mapLe_start, hwb_f j]
      TemporalWalk.liftSlice (by omega : 0 + ((p.1 + n) + (T - (p.1 + n))) ≤ T)
        (TemporalWalk.append w1b' w2' hm2)
    refine ⟨wcat, fun q hq v hv ↦ ?_⟩
    rcases List.mem_cons.mp hq with rfl | hqrest
    · obtain ⟨j, hj⟩ := hcov1 v hv
      refine ⟨j, ?_⟩
      apply TemporalWalk.visited_subset_liftSlice
      apply TemporalWalk.visited_left_subset_append
      rw [TemporalWalk.mapLe_visited]
      apply TemporalWalk.visited_left_subset_append
      rw [TemporalWalk.mapLe_visited]
      exact hj
    · obtain ⟨j, hj⟩ := hcov2 q hqrest v hv
      refine ⟨j, ?_⟩
      apply TemporalWalk.visited_subset_liftSlice
      apply TemporalWalk.visited_right_subset_append
      rw [TemporalWalk.mapLe_visited]
      exact hj

/-- Partitioning a finite set `S` into at most `|S| / b + 1` chunks of cardinality at most `b`. -/
private lemma exists_chunks_of_finset {b : ℕ} (hb : 1 ≤ b) (S : Finset V) :
    ∃ L : List (Finset V),
      (∀ C ∈ L, C.card ≤ b) ∧
      (∀ v ∈ S, ∃ C ∈ L, v ∈ C) ∧
      (L.length : ℝ) ≤ (S.card : ℝ) / (b : ℝ) + 1 := by
  classical
  suffices hstrong : ∀ (k : ℕ) (A : Finset V), A.card ≤ k →
      ∃ L : List (Finset V),
        (∀ C ∈ L, C.card ≤ b) ∧
        (∀ v ∈ A, ∃ C ∈ L, v ∈ C) ∧
        L.length * b ≤ A.card + b - 1 by
    obtain ⟨L, hcard, hcov, hlen⟩ := hstrong S.card S le_rfl
    refine ⟨L, hcard, hcov, ?_⟩
    have hb_rpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlen_r : (L.length : ℝ) * (b : ℝ) ≤ (S.card : ℝ) + (b : ℝ) := by
      have h1 : L.length * b ≤ S.card + b := by omega
      exact_mod_cast h1
    rw [← mul_le_mul_iff_left₀ hb_rpos]
    calc (L.length : ℝ) * (b : ℝ) ≤ (S.card : ℝ) + (b : ℝ) := hlen_r
      _ = ((S.card : ℝ) / (b : ℝ) + 1) * (b : ℝ) := by field_simp
  intro k
  induction k with
  | zero =>
    intro A hA
    have hAe : A = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hAe
    exact ⟨[], by simp, by simp, by simp⟩
  | succ k ih =>
    intro A hA
    by_cases hle : A.card ≤ b
    · by_cases hA0 : A = ∅
      · subst hA0
        exact ⟨[], by simp, by simp, by simp⟩
      · have hpos : 1 ≤ A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA0)
        refine ⟨[A], ?_, ?_, ?_⟩
        · intro C hC; rw [List.mem_singleton.mp hC]; exact hle
        · intro v hv; exact ⟨A, List.mem_singleton_self A, hv⟩
        · simp; omega
    · push Not at hle
      obtain ⟨C, hCA, hCcard⟩ := Finset.exists_subset_card_eq (le_of_lt hle)
      let A' := A \ C
      have hsplit : A'.card + C.card = A.card := Finset.card_sdiff_add_card_eq_card hCA
      have hA'_le : A'.card ≤ k := by omega
      obtain ⟨L', hL'card, hL'cov, hL'len⟩ := ih A' hA'_le
      refine ⟨C :: L', ?_, ?_, ?_⟩
      · intro X hX
        rcases List.mem_cons.mp hX with rfl | hX'
        · omega
        · exact hL'card X hX'
      · intro v hv
        by_cases hvC : v ∈ C
        · exact ⟨C, List.mem_cons_self .., hvC⟩
        · obtain ⟨X, hXL, hvX⟩ := hL'cov v (Finset.mem_sdiff.mpr ⟨hv, hvC⟩)
          exact ⟨X, List.mem_cons_of_mem C hXL, hvX⟩
      · simp only [List.length_cons]
        have hmul : (L'.length + 1) * b = L'.length * b + b := by ring
        omega

/-- Helper: if a positive real is at most `(T : ℝ)`, then `1 ≤ T`. -/
private lemma one_le_of_pos_le_natCast {T : ℕ} {x : ℝ} (hx : 0 < x) (h : x ≤ (T : ℝ)) : 1 ≤ T := by
  by_contra h0
  have hT0 : (T : ℝ) = 0 := by exact_mod_cast (show T = 0 by omega)
  linarith

/-- Per-region snapshot budget used in `exploration_of_strictDivision_multi_agent_sharp`. -/
private noncomputable def regionTaskLen [DecidableEq V] {T r b : ℕ}
    (G : TemporalGraph V T) (D : RBDivision G.underlying r b) (R : Finset V) : ℕ :=
  let B := regionBoundary G.underlying D.sep R
  let G_R := regionCleanGraph G R B
  if b ≤ r then
    Nat.ceil (100 * ((R ∪ B).card : ℝ) * (b : ℝ) ^ 3 *
      Real.sqrt (max 1 G_R.avgDegree * (r : ℝ) * ((Nat.log 2 r + 1 : ℕ) : ℝ)))
  else
    4 * b ^ 2 * r

/-- Exploring a single region `R ∈ D.regions` with `b` agents in any slice of length
`regionTaskLen G D R`. -/
private lemma explore_single_region [DecidableEq V] [Nonempty V] {T r b : ℕ}
    (G : TemporalGraph V T) (D : RBDivision G.underlying r b)
    (hb1 : 1 ≤ b) (hT_pos : 1 ≤ T) (hconn : G.IsAlwaysConnected)
    {R : Finset V} (hR : R ∈ D.regions) (a : ℕ) (ha : a + regionTaskLen G D R ≤ T) :
    ∃ walks : Fin b → TemporalWalk (G.slice a (regionTaskLen G D R) ha),
      ∀ v ∈ (R : Set V), ∃ j : Fin b, v ∈ (walks j).visited := by
  classical
  by_cases hRe : R = ∅
  · subst hRe
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact ⟨fun _ ↦ TemporalWalk.stay _ v₀, by simp⟩
  · have hRne : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hRe
    let B := regionBoundary G.underlying D.sep R
    let G_R := regionCleanGraph G R B
    let Ga := G.slice a (regionTaskLen G D R) ha
    have hconn_a : Ga.IsAlwaysConnected := hconn.slice a (regionTaskLen G D R) ha
    have hclosed_a : ∀ u ∈ R, ∀ v : V, Ga.underlying.Adj u v → v ∈ R ∪ B :=
      fun u hu v hadj ↦ D.adj_mem_union_boundary hR hu (G.underlying_slice_le a _ ha hadj)
    let W := R ∪ B
    let Ga_R := regionCleanGraph Ga R B
    have hsub_GR : Ga_R.underlying ≤ G_R.underlying := by
      intro x y hxy
      rw [TemporalGraph.underlying_adj_iff] at hxy ⊢
      obtain ⟨i, hi_adj, hnotB⟩ := hxy
      exact ⟨⟨a + i.val, by omega⟩, hi_adj, hnotB⟩
    have havg_le : Ga_R.avgDegree ≤ G_R.avgDegree := TemporalGraph.avgDegree_mono hsub_GR
    have hex_SR : ∃ S_R : Finset {v : V // v ∈ W}, S_R.Nonempty ∧ S_R.card ≤ b ∧
        Ga_R.IsAlwaysSConnected (S_R : Set {v : V // v ∈ W}) := by
      by_cases hBne : B.Nonempty
      · let S_R : Finset {v : V // v ∈ W} := Finset.univ.filter fun x ↦ x.val ∈ B
        have hSR_card : S_R.card ≤ b := by
          have hinj : S_R.image Subtype.val ⊆ B := by
            intro v hv
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
            exact (Finset.mem_filter.mp hx).2
          calc S_R.card = (S_R.image Subtype.val).card :=
                (Finset.card_image_of_injective _ Subtype.val_injective).symm
            _ ≤ B.card := Finset.card_le_card hinj
            _ ≤ b := D.card_boundary_le R hR
        have hSR_ne : S_R.Nonempty := by
          obtain ⟨s₀, hs₀⟩ := hBne
          exact ⟨⟨s₀, Finset.mem_union_right R hs₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₀⟩⟩
        have hSR_conn : Ga_R.IsAlwaysSConnected (S_R : Set {v : V // v ∈ W}) := by
          have h := isAlwaysSConnected_regionCleanGraph hconn_a hBne hclosed_a
          have hset : (S_R : Set {v : V // v ∈ W}) = {x | x.val ∈ B} := by
            ext x; simp [S_R]
          rwa [hset]
        exact ⟨S_R, hSR_ne, hSR_card, hSR_conn⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hBne
        obtain ⟨v₀, hv₀⟩ := hRne
        let x₀ : {v : V // v ∈ W} := ⟨v₀, Finset.mem_union_left _ hv₀⟩
        refine ⟨{x₀}, Finset.singleton_nonempty x₀, by simpa using hb1, ?_⟩
        have hR_univ : ∀ v : V, v ∈ R := by
          intro v
          have hreachU : G.underlying.Reachable v₀ v := by
            rw [TemporalGraph.isAlwaysConnected_iff] at hconn
            exact ((hconn ⟨0, hT_pos⟩) v₀ v).mono (G.le_underlying ⟨0, hT_pos⟩)
          obtain ⟨p⟩ := hreachU
          have hwalk_R : ∀ {x y : V}, G.underlying.Walk x y → x ∈ R → y ∈ R := by
            intro x y q
            induction q with
            | nil => intro hx; exact hx
            | @cons x y z hxy _ ih =>
              intro hx
              have hy := D.adj_mem_union_boundary hR hx hxy
              have hyR : y ∈ R := by simpa [B, hBne] using hy
              exact ih hyR
          exact hwalk_R p hv₀
        rw [TemporalGraph.isAlwaysSConnected_iff]
        intro t y
        refine ⟨x₀, Finset.mem_coe.mpr (Finset.mem_singleton_self x₀), ?_⟩
        rw [TemporalGraph.isAlwaysConnected_iff] at hconn_a
        obtain ⟨p⟩ := (hconn_a t) x₀.val y.val
        have hlift : ∀ {a₁ a₂ : V} (q : (Ga t).Walk a₁ a₂) (ha₁ : a₁ ∈ W) (ha₂ : a₂ ∈ W),
            (Ga_R t).Reachable ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ := by
          intro a₁ a₂ q
          induction q with
          | nil => intro _ _; exact SimpleGraph.Reachable.refl _
          | @cons a₁ a₂ a₃ hadj _ ih =>
            intro ha₁ ha₃
            have ha₂ : a₂ ∈ W := Finset.mem_union_left _ (hR_univ a₂)
            have hadj' : (Ga_R t).Adj ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ := by
              refine ⟨hadj, ?_⟩
              simp [B, hBne]
            exact hadj'.reachable.trans (ih ha₂ ha₃)
        exact hlift p x₀.property y.property
    obtain ⟨S_R, hSR_ne, hSR_card, hSR_conn⟩ := hex_SR
    let X_R : Finset {v : V // v ∈ W} := Finset.univ.filter fun x ↦ x.val ∈ R
    have hXR_card : X_R.card ≤ r := by
      have hinj : X_R.image Subtype.val ⊆ R := by
        intro v hv
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
        exact (Finset.mem_filter.mp hx).2
      calc X_R.card = (X_R.image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ R.card := Finset.card_le_card hinj
        _ ≤ r := D.card_region_le R hR
    have hW_card : Fintype.card {v : V // v ∈ W} = W.card := Fintype.card_coe W
    have hexp_R : Ga_R.IsExplorableReturning (S_R : Set _) (X_R : Set _) := by
      by_cases hbr : b ≤ r
      · apply exploring_S_always_connected_sharp Ga_R hSR_ne hSR_conn
        have hceil : 100 * (W.card : ℝ) * (b : ℝ) ^ 3 *
            Real.sqrt (max 1 G_R.avgDegree * (r : ℝ) * ((Nat.log 2 r + 1 : ℕ) : ℝ)) ≤
            (regionTaskLen G D R : ℝ) := by
          simp only [regionTaskLen, hbr, ite_true]
          exact Nat.le_ceil _
        refine le_trans ?_ hceil
        rw [hW_card]
        have hSR3 : (S_R.card : ℝ) ^ 3 ≤ (b : ℝ) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hSR_card) 3
        have hsqrt : Real.sqrt (max 1 Ga_R.avgDegree * (X_R.card : ℝ) *
            ((Nat.log 2 X_R.card + 1 : ℕ) : ℝ)) ≤
            Real.sqrt (max 1 G_R.avgDegree * (r : ℝ) * ((Nat.log 2 r + 1 : ℕ) : ℝ)) := by
          apply Real.sqrt_le_sqrt
          have hD : max 1 Ga_R.avgDegree ≤ max 1 G_R.avgDegree := max_le_max_left 1 havg_le
          have hXr : (X_R.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hXR_card
          have hLr : ((Nat.log 2 X_R.card + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 r + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.succ_le_succ (Nat.log_mono_right hXR_card)
          have h1 : max 1 Ga_R.avgDegree * (X_R.card : ℝ) ≤ max 1 G_R.avgDegree * (r : ℝ) :=
            mul_le_mul hD hXr (Nat.cast_nonneg _) (le_trans zero_le_one (le_max_left _ _))
          exact mul_le_mul h1 hLr (Nat.cast_nonneg _)
            (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (Nat.cast_nonneg _))
        exact mul_le_mul (mul_le_mul_of_nonneg_left hSR3 (by positivity)) hsqrt
          (Real.sqrt_nonneg _) (by positivity)
      · apply isExplorableReturning_by_there_and_back hSR_ne hSR_conn
        rw [hW_card]
        have hW_le : W.card ≤ 2 * b := by
          have h1 := Finset.card_union_le R B
          have h2 := D.card_region_le R hR
          have h3 := D.card_boundary_le R hR
          dsimp only [W, B] at h1 ⊢
          omega
        simp only [regionTaskLen, hbr, ite_false]
        calc 2 * W.card * S_R.card * X_R.card
            ≤ 2 * (2 * b) * b * r := by gcongr
          _ = 4 * b ^ 2 * r := by ring
    rw [TemporalGraph.isExplorableReturning_iff] at hexp_R
    obtain ⟨walksR, _, hcovR⟩ := hexp_R
    have heq_SR : Fintype.card {x // x ∈ (S_R : Set {v : V // v ∈ W})} = S_R.card := by simp
    let e : Fin S_R.card ≃ {x // x ∈ (S_R : Set {v : V // v ∈ W})} :=
      (Fintype.equivFinOfCardEq heq_SR).symm
    obtain ⟨s₀, hs₀⟩ := hSR_ne
    refine ⟨fun j ↦
        if hj : j.val < S_R.card then
          liftRegionCleanWalk (walksR (e ⟨j.val, hj⟩))
        else
          liftRegionCleanWalk (walksR ⟨s₀, hs₀⟩),
      fun v hv ↦ ?_⟩
    have hvR : v ∈ R := Finset.mem_coe.mp hv
    have hvXR : (⟨v, Finset.mem_union_left _ hvR⟩ : {x : V // x ∈ W}) ∈ (X_R : Set _) := by
      simp [X_R, hvR]
    obtain ⟨s, hs_vis⟩ := hcovR ⟨v, Finset.mem_union_left _ hvR⟩ hvXR
    let k := e.symm s
    refine ⟨⟨k.val, lt_of_lt_of_le k.isLt hSR_card⟩, ?_⟩
    simp only [k.isLt, dite_true]
    have hs_eq : e ⟨k.val, k.isLt⟩ = s := e.apply_symm_apply s
    rw [hs_eq]
    exact mem_visited_liftRegionCleanWalk (walksR s) hs_vis

/-- Sharp form of Theorem `thm:R_B_devision` (`main.tex:393-403`):
for every strictness constant `c > 0`, there exists `C > 0` such that any always-connected temporal
graph `G` on `n ≥ 2` vertices whose underlying graph admits a strict `(r, b)`-division (`r ≥ 1`,
`b ≥ 1`) can be explored by `b` agents in
`C * (n * √r * b^3 * √Δ * √(Nat.log 2 r + 1) + n^2 / r)` snapshots. -/
theorem exploration_of_strictDivision_multi_agent_sharp (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] {T r b : ℕ} (G : TemporalGraph V T)
        (D : RBDivision G.underlying r b),
        2 ≤ Fintype.card V →
        1 ≤ r →
        1 ≤ b →
        G.IsAlwaysConnected →
        D.IsStrict c →
        C * ((Fintype.card V : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 3 *
            Real.sqrt G.avgDegree * Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) +
          (Fintype.card V : ℝ) ^ 2 / (r : ℝ)) ≤ (T : ℝ) →
        G.IsExplorableBy b := by
  let C : ℝ := 100 * Real.sqrt (2 * c * (2 + c)) + 4 * c + 3 * c + 2
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, ?_⟩
  intro V _ T r b G D hn2 hr1 hb1 hconn hstrict hT
  classical
  set n := Fintype.card V
  have hn_pos : 0 < n := by omega
  have hne : Nonempty V := Fintype.card_pos_iff.mp hn_pos
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hr_rpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_rpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_ge1 : (1 : ℝ) ≤ ((Nat.log 2 r + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos _)
  have hT_pos : 1 ≤ T := one_le_of_pos_le_natCast (by
    have h1 : 0 ≤ (n : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 3 * Real.sqrt G.avgDegree *
        Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) := by have := G.avgDegree_nonneg; positivity
    have h2 : 0 < (n : ℝ) ^ 2 / (r : ℝ) := by positivity
    nlinarith) hT
  have hΔ_ge1 : 1 ≤ G.avgDegree := hconn.one_le_avgDegree hT_pos hn2
  have hΔ_pos : 0 < G.avgDegree := by linarith
  let B_of : Finset V → Finset V := fun R ↦ regionBoundary G.underlying D.sep R
  let G_of : (R : Finset V) → TemporalGraph {v : V // v ∈ R ∪ B_of R} T :=
    fun R ↦ regionCleanGraph G R (B_of R)
  let regLen : Finset V → ℕ := regionTaskLen G D
  have hreg_task : ∀ R ∈ D.regions, ∀ (a : ℕ) (ha : a + regLen R ≤ T),
      ∃ walks : Fin b → TemporalWalk (G.slice a (regLen R) ha),
        ∀ v ∈ (R : Set V), ∃ j : Fin b, v ∈ (walks j).visited := fun R hR a ha ↦
    explore_single_region G D hb1 hT_pos hconn hR a ha
  -- Build separator chunks (each of size `≤ b`, explored in `0` snapshots).
  obtain ⟨chunks, hch_card, hch_cov, hch_len⟩ := exists_chunks_of_finset hb1 D.sep
  have hch_task : ∀ C ∈ chunks, ∀ (a : ℕ) (ha : a + 0 ≤ T),
      ∃ walks : Fin b → TemporalWalk (G.slice a 0 ha),
        ∀ v ∈ (C : Set V), ∃ j : Fin b, v ∈ (walks j).visited := by
    intro C hC a ha
    obtain ⟨v₀⟩ := hne
    by_cases hCe : C = ∅
    · subst hCe; exact ⟨fun _ ↦ TemporalWalk.stay _ v₀, by simp⟩
    · have heqC : Fintype.card {x // x ∈ (C : Set V)} = C.card := by simp
      let e : Fin C.card ≃ {x // x ∈ (C : Set V)} := (Fintype.equivFinOfCardEq heqC).symm
      refine ⟨fun j ↦
          if hj : j.val < C.card then
            TemporalWalk.stay _ (e ⟨j.val, hj⟩).val
          else
            TemporalWalk.stay _ v₀,
        fun v hv ↦ ?_⟩
      let k := e.symm ⟨v, hv⟩
      refine ⟨⟨k.val, lt_of_lt_of_le k.isLt (hch_card C hC)⟩, ?_⟩
      simp only [k.isLt, dite_true]
      have hmem := TemporalWalk.start_mem_visited
        (TemporalWalk.stay (G.slice a 0 ha) (e ⟨k.val, k.isLt⟩).val)
      rw [TemporalWalk.stay_start] at hmem
      have hv_eq : (e ⟨k.val, k.isLt⟩).val = v := by
        have : e ⟨k.val, k.isLt⟩ = ⟨v, hv⟩ := e.apply_symm_apply ⟨v, hv⟩
        exact congrArg Subtype.val this
      rw [← hv_eq]
      exact hmem
  -- Assemble the full list of tasks: all regions + all separator chunks.
  let regList : List (Finset V) := D.regions.toList
  let tasks : List (ℕ × Set V) :=
    (regList.map fun (R : Finset V) ↦ (regLen R, (R : Set V))) ++
    (chunks.map fun (C : Finset V) ↦ ((0 : ℕ), (C : Set V)))
  -- Bound the sum of region exploration lengths.
  have hsum_regLen : ((∑ R ∈ D.regions, regLen R : ℕ) : ℝ) ≤
      (100 * Real.sqrt (2 * c * (2 + c)) + 4 * c) *
        ((n : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 3 * Real.sqrt G.avgDegree *
          Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ)) +
      c * (n : ℝ) / (r : ℝ) := by
    have hq_le : (D.regions.card : ℝ) ≤ c * (n : ℝ) / (r : ℝ) := hstrict.1
    by_cases hbr : b ≤ r
    · -- Case `b ≤ r`: apply Cauchy–Schwarz across regions.
      have hceil_sum : ((∑ R ∈ D.regions, regLen R : ℕ) : ℝ) ≤
          (∑ R ∈ D.regions,
            100 * ((R ∪ B_of R).card : ℝ) * (b : ℝ) ^ 3 *
              Real.sqrt (max 1 (G_of R).avgDegree * (r : ℝ) *
                ((Nat.log 2 r + 1 : ℕ) : ℝ))) + (D.regions.card : ℝ) := by
        rw [Nat.cast_sum]
        calc ∑ R ∈ D.regions, (regLen R : ℝ)
            ≤ ∑ R ∈ D.regions,
                (100 * ((R ∪ B_of R).card : ℝ) * (b : ℝ) ^ 3 *
                  Real.sqrt (max 1 (G_of R).avgDegree * (r : ℝ) *
                    ((Nat.log 2 r + 1 : ℕ) : ℝ)) + 1) := by
              refine Finset.sum_le_sum fun R _ ↦ ?_
              simp only [regLen, regionTaskLen, hbr, ite_true]
              exact le_of_lt (Nat.ceil_lt_add_one (by positivity))
          _ = (∑ R ∈ D.regions, _) + ∑ _R ∈ D.regions, (1 : ℝ) := Finset.sum_add_distrib
          _ = _ := by simp
      -- Bound each region's `n_R * √(max 1 Δ_R) ≤ √(2 r) * √(n_R + n_R Δ_R)`.
      let nR : Finset V → ℝ := fun R ↦ ((R ∪ B_of R).card : ℝ)
      let eR : Finset V → ℝ := fun R ↦
        (∑ x : {v : V // v ∈ R ∪ B_of R}, ((G_of R).underlying.degree x : ℝ))
      have hnR_le : ∀ R ∈ D.regions, nR R ≤ 2 * (r : ℝ) := by
        intro R hR
        have h1 : (R ∪ B_of R).card ≤ 2 * r := by
          have := Finset.card_union_le R (B_of R)
          have := D.card_region_le R hR
          have := D.card_boundary_le R hR
          dsimp [B_of] at *
          omega
        dsimp [nR]
        exact_mod_cast h1
      have hprod_R : ∀ R ∈ D.regions,
          nR R * Real.sqrt (max 1 (G_of R).avgDegree) ≤
          Real.sqrt (2 * (r : ℝ)) * Real.sqrt (nR R + eR R) := by
        intro R hR
        have hnR_nn : 0 ≤ nR R := Nat.cast_nonneg _
        have hmul_le : nR R * max 1 (G_of R).avgDegree ≤ nR R + eR R := by
          by_cases hWe : (R ∪ B_of R).card = 0
          · have : nR R = 0 := by simp [nR, hWe]
            rw [this, zero_mul, zero_add]
            exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
          · have hWne : Nonempty {v : V // v ∈ R ∪ B_of R} := by
              obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (R ∪ B_of R).card)
              exact ⟨⟨v, hv⟩⟩
            have hdeg_eq : eR R = (G_of R).avgDegree * nR R := by
              have h := TemporalGraph.sum_degree_underlying_eq (G_of R)
              rw [Fintype.card_coe] at h
              exact h
            rw [mul_max_of_nonneg _ _ hnR_nn, mul_one, mul_comm (nR R), ← hdeg_eq]
            exact max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))
              (le_add_of_nonneg_left hnR_nn)
        calc nR R * Real.sqrt (max 1 (G_of R).avgDegree)
            = Real.sqrt (nR R) * Real.sqrt (nR R) * Real.sqrt (max 1 (G_of R).avgDegree) := by
                rw [Real.mul_self_sqrt hnR_nn]
          _ = Real.sqrt (nR R) * Real.sqrt (nR R * max 1 (G_of R).avgDegree) := by
                rw [mul_assoc, ← Real.sqrt_mul hnR_nn]
          _ ≤ Real.sqrt (2 * (r : ℝ)) * Real.sqrt (nR R + eR R) :=
                mul_le_mul (Real.sqrt_le_sqrt (hnR_le R hR)) (Real.sqrt_le_sqrt hmul_le)
                  (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      -- Sum `nR R` across regions: `≤ (1 + c) * n`.
      have hsum_nR : ∑ R ∈ D.regions, nR R ≤ (1 + c) * (n : ℝ) := by
        have hsum_R : ∑ R ∈ D.regions, (R.card : ℝ) ≤ (n : ℝ) := by
          have hnat : ∑ R ∈ D.regions, R.card ≤ n := by
            have hbi : (D.regions.biUnion id).card = ∑ R ∈ D.regions, R.card :=
              Finset.card_biUnion D.pairwise_disjoint
            rw [← hbi]
            exact Finset.card_le_univ _
          exact_mod_cast hnat
        have hsum_B : ∑ R ∈ D.regions, ((B_of R).card : ℝ) ≤ c * (n : ℝ) := by
          calc ∑ R ∈ D.regions, ((B_of R).card : ℝ)
              ≤ ∑ _R ∈ D.regions, (r : ℝ) := by
                refine Finset.sum_le_sum fun R hR ↦ ?_
                have : (B_of R).card ≤ r := (D.card_boundary_le R hR).trans hbr
                exact_mod_cast this
            _ = (D.regions.card : ℝ) * (r : ℝ) := by simp
            _ ≤ (c * (n : ℝ) / (r : ℝ)) * (r : ℝ) :=
                mul_le_mul_of_nonneg_right hq_le (Nat.cast_nonneg r)
            _ = c * (n : ℝ) := by field_simp
        calc ∑ R ∈ D.regions, nR R
            ≤ ∑ R ∈ D.regions, ((R.card : ℝ) + ((B_of R).card : ℝ)) := by
              refine Finset.sum_le_sum fun R _ ↦ ?_
              have : (R ∪ B_of R).card ≤ R.card + (B_of R).card := Finset.card_union_le R (B_of R)
              dsimp [nR]
              exact_mod_cast this
          _ = (∑ R ∈ D.regions, (R.card : ℝ)) + ∑ R ∈ D.regions, ((B_of R).card : ℝ) :=
              Finset.sum_add_distrib
          _ ≤ (n : ℝ) + c * (n : ℝ) := add_le_add hsum_R hsum_B
          _ = (1 + c) * (n : ℝ) := by ring
      -- Sum `eR R` across regions: `≤ n * Δ`.
      have hsum_eR : ∑ R ∈ D.regions, eR R ≤ (n : ℝ) * G.avgDegree := by
        have hnat := sum_regionCleanGraph_degrees_le G D
        have hr_le : (∑ R ∈ D.regions, eR R) ≤ ∑ v : V, (G.underlying.degree v : ℝ) := by
          dsimp only [eR, G_of, B_of]
          exact_mod_cast hnat
        rw [TemporalGraph.sum_degree_underlying_eq G, mul_comm] at hr_le
        exact hr_le
      -- Cauchy–Schwarz: `∑ √(nR + eR) ≤ √q * √(∑ (nR + eR))`.
      have hCS : ∑ R ∈ D.regions, Real.sqrt (nR R + eR R) ≤
          Real.sqrt (D.regions.card : ℝ) * Real.sqrt ((2 + c) * (n : ℝ) * G.avgDegree) := by
        have hsq : (∑ R ∈ D.regions, Real.sqrt (nR R + eR R)) ^ 2 ≤
            (D.regions.card : ℝ) * ∑ R ∈ D.regions, (nR R + eR R) := by
          have h := Finset.sum_mul_sq_le_sq_mul_sq D.regions (fun _ ↦ (1 : ℝ))
            (fun R ↦ Real.sqrt (nR R + eR R))
          simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
          refine h.trans_eq ?_
          congr 1
          refine Finset.sum_congr rfl fun R _ ↦ ?_
          exact Real.sq_sqrt (add_nonneg (Nat.cast_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))
        have hsum_tot : ∑ R ∈ D.regions, (nR R + eR R) ≤ (2 + c) * (n : ℝ) * G.avgDegree := by
          rw [Finset.sum_add_distrib]
          have h1 : (1 + c) * (n : ℝ) ≤ (1 + c) * (n : ℝ) * G.avgDegree := by
            have hnn : 0 ≤ (1 + c) * (n : ℝ) := by positivity
            nlinarith
          linarith
        have hsq2 : (∑ R ∈ D.regions, Real.sqrt (nR R + eR R)) ^ 2 ≤
            (Real.sqrt (D.regions.card : ℝ) * Real.sqrt ((2 + c) * (n : ℝ) * G.avgDegree)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (by positivity)]
          exact hsq.trans (mul_le_mul_of_nonneg_left hsum_tot (Nat.cast_nonneg _))
        by_contra hlt
        push Not at hlt
        have hnn : 0 ≤ Real.sqrt (D.regions.card : ℝ) *
            Real.sqrt ((2 + c) * (n : ℝ) * G.avgDegree) := by positivity
        exact absurd (sq_lt_sq' (by linarith) hlt) (not_lt.mpr hsq2)
      -- Combine the pieces.
      have hmain_sum : ∑ R ∈ D.regions,
            100 * nR R * (b : ℝ) ^ 3 *
              Real.sqrt (max 1 (G_of R).avgDegree * (r : ℝ) *
                ((Nat.log 2 r + 1 : ℕ) : ℝ)) ≤
          100 * Real.sqrt (2 * c * (2 + c)) *
            ((n : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 3 * Real.sqrt G.avgDegree *
              Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ)) := by
        have hfactor : ∀ R ∈ D.regions,
            100 * nR R * (b : ℝ) ^ 3 *
              Real.sqrt (max 1 (G_of R).avgDegree * (r : ℝ) *
                ((Nat.log 2 r + 1 : ℕ) : ℝ)) ≤
            (100 * (b : ℝ) ^ 3 * Real.sqrt (r : ℝ) *
              Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) * Real.sqrt (2 * (r : ℝ))) *
              Real.sqrt (nR R + eR R) := by
          intro R hR
          have hsplit : Real.sqrt (max 1 (G_of R).avgDegree * (r : ℝ) *
              ((Nat.log 2 r + 1 : ℕ) : ℝ)) =
              Real.sqrt (max 1 (G_of R).avgDegree) * Real.sqrt (r : ℝ) *
                Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
          rw [hsplit]
          have hpr := hprod_R R hR
          have hpref : 0 ≤ 100 * (b : ℝ) ^ 3 * Real.sqrt (r : ℝ) *
              Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) := by positivity
          calc 100 * nR R * (b : ℝ) ^ 3 *
                (Real.sqrt (max 1 (G_of R).avgDegree) * Real.sqrt (r : ℝ) *
                  Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ))
              = (100 * (b : ℝ) ^ 3 * Real.sqrt (r : ℝ) *
                  Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ)) *
                (nR R * Real.sqrt (max 1 (G_of R).avgDegree)) := by ring
            _ ≤ (100 * (b : ℝ) ^ 3 * Real.sqrt (r : ℝ) *
                  Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ)) *
                (Real.sqrt (2 * (r : ℝ)) * Real.sqrt (nR R + eR R)) :=
                mul_le_mul_of_nonneg_left hpr hpref
            _ = _ := by ring
        have hsqrt_comb :
            Real.sqrt (2 * (r : ℝ)) * Real.sqrt (D.regions.card : ℝ) *
              Real.sqrt ((2 + c) * (n : ℝ) * G.avgDegree) ≤
            Real.sqrt (2 * c * (2 + c)) * (n : ℝ) * Real.sqrt G.avgDegree := by
          have hq_sqrt : Real.sqrt (2 * (r : ℝ)) * Real.sqrt (D.regions.card : ℝ) ≤
              Real.sqrt (2 * c * (n : ℝ)) := by
            rw [← Real.sqrt_mul (by positivity)]
            apply Real.sqrt_le_sqrt
            calc 2 * (r : ℝ) * (D.regions.card : ℝ)
                ≤ 2 * (r : ℝ) * (c * (n : ℝ) / (r : ℝ)) :=
                  mul_le_mul_of_nonneg_left hq_le (by positivity)
              _ = 2 * c * (n : ℝ) := by field_simp
          calc Real.sqrt (2 * (r : ℝ)) * Real.sqrt (D.regions.card : ℝ) *
                Real.sqrt ((2 + c) * (n : ℝ) * G.avgDegree)
              ≤ Real.sqrt (2 * c * (n : ℝ)) * Real.sqrt ((2 + c) * (n : ℝ) * G.avgDegree) :=
                mul_le_mul_of_nonneg_right hq_sqrt (Real.sqrt_nonneg _)
            _ = Real.sqrt (2 * c * (n : ℝ) * ((2 + c) * (n : ℝ) * G.avgDegree)) :=
                (Real.sqrt_mul (by positivity) _).symm
            _ = Real.sqrt ((2 * c * (2 + c)) * (n : ℝ) ^ 2 * G.avgDegree) := by
                congr 1; ring
            _ = Real.sqrt (2 * c * (2 + c)) * Real.sqrt ((n : ℝ) ^ 2) * Real.sqrt G.avgDegree := by
                rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
            _ = Real.sqrt (2 * c * (2 + c)) * (n : ℝ) * Real.sqrt G.avgDegree := by
                rw [Real.sqrt_sq (Nat.cast_nonneg n)]
        calc ∑ R ∈ D.regions,
              100 * nR R * (b : ℝ) ^ 3 *
                Real.sqrt (max 1 (G_of R).avgDegree * (r : ℝ) *
                  ((Nat.log 2 r + 1 : ℕ) : ℝ))
            ≤ ∑ R ∈ D.regions,
                (100 * (b : ℝ) ^ 3 * Real.sqrt (r : ℝ) *
                  Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) * Real.sqrt (2 * (r : ℝ))) *
                Real.sqrt (nR R + eR R) := Finset.sum_le_sum hfactor
          _ = (100 * (b : ℝ) ^ 3 * Real.sqrt (r : ℝ) *
                Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ)) *
              (Real.sqrt (2 * (r : ℝ)) * ∑ R ∈ D.regions, Real.sqrt (nR R + eR R)) := by
                rw [← Finset.mul_sum]; ring
          _ ≤ (100 * (b : ℝ) ^ 3 * Real.sqrt (r : ℝ) *
                Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ)) *
              (Real.sqrt (2 * (r : ℝ)) *
                (Real.sqrt (D.regions.card : ℝ) *
                  Real.sqrt ((2 + c) * (n : ℝ) * G.avgDegree))) := by
                gcongr
          _ = (100 * (b : ℝ) ^ 3 * Real.sqrt (r : ℝ) *
                Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ)) *
              (Real.sqrt (2 * (r : ℝ)) * Real.sqrt (D.regions.card : ℝ) *
                Real.sqrt ((2 + c) * (n : ℝ) * G.avgDegree)) := by ring
          _ ≤ (100 * (b : ℝ) ^ 3 * Real.sqrt (r : ℝ) *
                Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ)) *
              (Real.sqrt (2 * c * (2 + c)) * (n : ℝ) * Real.sqrt G.avgDegree) := by
                gcongr
          _ = _ := by ring
      have hterm_nn : 0 ≤ (n : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 3 * Real.sqrt G.avgDegree *
          Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) := by positivity
      linarith [hceil_sum, hmain_sum, hq_le, mul_nonneg (show 0 ≤ 4 * c by positivity) hterm_nn]
    · -- Case `b > r`: each region costs `4 * b^2 * r`, summing to `≤ 4 * c * n * b^2`.
      have hsum_eq : ((∑ R ∈ D.regions, regLen R : ℕ) : ℝ) =
          (D.regions.card : ℝ) * (4 * (b : ℝ) ^ 2 * (r : ℝ)) := by
        simp only [regLen, regionTaskLen, hbr, ite_false, Finset.sum_const, smul_eq_mul,
          Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h1 : (D.regions.card : ℝ) * (4 * (b : ℝ) ^ 2 * (r : ℝ)) ≤
        4 * c * (n : ℝ) * (b : ℝ) ^ 2 := by
        calc (D.regions.card : ℝ) * (4 * (b : ℝ) ^ 2 * (r : ℝ))
            ≤ (c * (n : ℝ) / (r : ℝ)) * (4 * (b : ℝ) ^ 2 * (r : ℝ)) :=
              mul_le_mul_of_nonneg_right hq_le (by positivity)
          _ = 4 * c * (n : ℝ) * (b : ℝ) ^ 2 := by field_simp
      have hfac_ge1 : (1 : ℝ) ≤ Real.sqrt (r : ℝ) * (b : ℝ) * Real.sqrt G.avgDegree *
          Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) := by
        have hr1' : (1 : ℝ) ≤ Real.sqrt (r : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hr1)
        have hb1' : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
        have hΔ1' : (1 : ℝ) ≤ Real.sqrt G.avgDegree := Real.one_le_sqrt.mpr hΔ_ge1
        have hL1' : (1 : ℝ) ≤ Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) := Real.one_le_sqrt.mpr hL_ge1
        calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
          _ ≤ Real.sqrt (r : ℝ) * (b : ℝ) * Real.sqrt G.avgDegree *
                Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) := by gcongr
      have hnb2 : 4 * c * (n : ℝ) * (b : ℝ) ^ 2 ≤
          4 * c * ((n : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 3 * Real.sqrt G.avgDegree *
            Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ)) := by
        calc 4 * c * (n : ℝ) * (b : ℝ) ^ 2
            = (4 * c * (n : ℝ) * (b : ℝ) ^ 2) * 1 := by ring
          _ ≤ (4 * c * (n : ℝ) * (b : ℝ) ^ 2) *
                (Real.sqrt (r : ℝ) * (b : ℝ) * Real.sqrt G.avgDegree *
                  Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hfac_ge1 (by positivity)
          _ = _ := by ring
      have hpos1 : 0 ≤ 100 * Real.sqrt (2 * c * (2 + c)) *
          ((n : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 3 * Real.sqrt G.avgDegree *
            Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ)) := by positivity
      have hpos2 : 0 ≤ c * (n : ℝ) / (r : ℝ) := by positivity
      linarith [hsum_eq, h1, hnb2]
  -- Check the total task budget against `T`.
  have hbudget : (tasks.map Prod.fst).sum + tasks.length * n ≤ T := by
    suffices hreal : (((tasks.map Prod.fst).sum + tasks.length * n : ℕ) : ℝ) ≤ (T : ℝ) by
      exact_mod_cast hreal
    have hsum_eq : (tasks.map Prod.fst).sum = ∑ R ∈ D.regions, regLen R := by
      have hzero : (List.map Prod.fst
          (chunks.map fun (C : Finset V) ↦ ((0 : ℕ), (C : Set V)))).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx
        simp only [List.mem_map, Prod.exists] at hx
        obtain ⟨_, _, ⟨_, _, hpair⟩, rfl⟩ := hx
        exact (Prod.mk.inj hpair).1.symm
      have hreg : (List.map Prod.fst
          (regList.map fun (R : Finset V) ↦ (regLen R, (R : Set V)))).sum =
          ∑ R ∈ D.regions, regLen R := by
        rw [List.map_map]
        have hcomp : Prod.fst ∘ (fun (R : Finset V) ↦ (regLen R, (R : Set V))) = regLen := rfl
        rw [hcomp, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
        rfl
      simp only [tasks, List.map_append, List.sum_append, hzero, hreg, add_zero]
    have hlen_eq : tasks.length = D.regions.card + chunks.length := by
      simp [tasks, regList]
    have hch_bound : (chunks.length : ℝ) ≤ c * (n : ℝ) / (r : ℝ) + 1 := by
      have hsep : (D.sep.card : ℝ) / (b : ℝ) ≤ c * (n : ℝ) / (r : ℝ) := by
        rw [div_le_iff₀ hb_rpos]
        exact hstrict.2
      linarith
    have hnr_le : c * (n : ℝ) / (r : ℝ) ≤ c * ((n : ℝ) ^ 2 / (r : ℝ)) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      calc c * (n : ℝ) / (r : ℝ) = (c * (n : ℝ) / (r : ℝ)) * 1 := by ring
        _ ≤ (c * (n : ℝ) / (r : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_left hn1 (by positivity)
        _ = c * ((n : ℝ) ^ 2 / (r : ℝ)) := by ring
    have hn_le_main : (n : ℝ) ≤ (n : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 3 *
        Real.sqrt G.avgDegree * Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) := by
      have hr1' : (1 : ℝ) ≤ Real.sqrt (r : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hr1)
      have hb3' : (1 : ℝ) ≤ (b : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hb1)
      have hΔ1' : (1 : ℝ) ≤ Real.sqrt G.avgDegree := Real.one_le_sqrt.mpr hΔ_ge1
      have hL1' : (1 : ℝ) ≤ Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) := Real.one_le_sqrt.mpr hL_ge1
      calc (n : ℝ) = (n : ℝ) * 1 * 1 * 1 * 1 := by ring
        _ ≤ (n : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 3 * Real.sqrt G.avgDegree *
              Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) := by gcongr
    have htrans : (tasks.length : ℝ) * (n : ℝ) ≤ 2 * c * ((n : ℝ) ^ 2 / (r : ℝ)) + (n : ℝ) := by
      rw [hlen_eq, Nat.cast_add]
      have hq_le' : (D.regions.card : ℝ) ≤ c * (n : ℝ) / (r : ℝ) := hstrict.1
      have hsum_len : (D.regions.card : ℝ) + (chunks.length : ℝ) ≤
        2 * c * (n : ℝ) / (r : ℝ) + 1 := by
        have hsplit : 2 * c * (n : ℝ) / (r : ℝ) = c * (n : ℝ) / (r : ℝ) + c * (n : ℝ) / (r : ℝ) :=
          by ring
        linarith [hq_le', hch_bound, hsplit]
      calc ((D.regions.card : ℝ) + (chunks.length : ℝ)) * (n : ℝ)
          ≤ (2 * c * (n : ℝ) / (r : ℝ) + 1) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hsum_len (Nat.cast_nonneg n)
        _ = 2 * c * ((n : ℝ) ^ 2 / (r : ℝ)) + (n : ℝ) := by ring
    rw [Nat.cast_add, Nat.cast_mul, hsum_eq]
    have hA_nn : 0 ≤ (n : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 3 * Real.sqrt G.avgDegree *
        Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) := by positivity
    have hB_nn : 0 ≤ (n : ℝ) ^ 2 / (r : ℝ) := by positivity
    calc ((∑ R ∈ D.regions, regLen R : ℕ) : ℝ) + (tasks.length : ℝ) * (n : ℝ)
        ≤ ((100 * Real.sqrt (2 * c * (2 + c)) + 4 * c) *
              ((n : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 3 * Real.sqrt G.avgDegree *
                Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ)) +
            c * ((n : ℝ) ^ 2 / (r : ℝ))) +
          (2 * c * ((n : ℝ) ^ 2 / (r : ℝ)) +
            ((n : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 3 * Real.sqrt G.avgDegree *
              Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ))) := by linarith
      _ ≤ C * ((n : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 3 * Real.sqrt G.avgDegree *
            Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) + (n : ℝ) ^ 2 / (r : ℝ)) := by
          dsimp [C]
          nlinarith [Real.sqrt_nonneg (2 * c * (2 + c))]
      _ ≤ (T : ℝ) := hT
  -- Run the chained multi-agent exploration.
  have htasks_ok : ∀ p ∈ tasks, ∀ (a : ℕ) (ha : a + p.1 ≤ T),
      ∃ walks : Fin b → TemporalWalk (G.slice a p.1 ha),
        ∀ v ∈ p.2, ∃ j : Fin b, v ∈ (walks j).visited := by
    intro p hp a ha
    simp only [tasks, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨R, hR, rfl⟩ | ⟨C, hC, rfl⟩
    · exact hreg_task R (Finset.mem_toList.mp hR) a ha
    · exact hch_task C hC a ha
  obtain ⟨walks, hcov⟩ := chain_multi_agent_tasks hconn tasks htasks_ok hbudget
  rw [TemporalGraph.isExplorableBy_iff]
  refine ⟨walks, fun v ↦ ?_⟩
  by_cases hvS : v ∈ D.sep
  · obtain ⟨C, hC, hvC⟩ := hch_cov v hvS
    exact hcov (0, (C : Set V))
      (List.mem_append_right _ (List.mem_map.mpr ⟨C, hC, rfl⟩)) v hvC
  · obtain ⟨R, hR, hvR⟩ := D.cover v hvS
    exact hcov (regLen R, (R : Set V))
      (List.mem_append_left _ (List.mem_map.mpr ⟨R, Finset.mem_toList.mpr hR, rfl⟩)) v hvR

/-- Helper: for `r ≥ 2`, `√(Nat.log 2 r + 1) ≤ 4 * (Real.log r)^(3/2)`. -/
private lemma sqrt_natLog_le_four_log_rpow32 {r : ℕ} (hr : 2 ≤ r) :
    Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) ≤ 4 * (Real.log (r : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hpow : 2 ^ Nat.log 2 r ≤ r := Nat.pow_log_le_self 2 (by omega)
  have hpow_r : (2 : ℝ) ^ Nat.log 2 r ≤ (r : ℝ) := by exact_mod_cast hpow
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h; exact h
  have hlogr : (1 / 2 : ℝ) ≤ Real.log (r : ℝ) :=
    hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hr))
  have hlog_pow : (Nat.log 2 r : ℝ) * Real.log 2 ≤ Real.log (r : ℝ) := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 r) hpow_r
    rwa [Real.log_pow] at h1
  have hnatLog : ((Nat.log 2 r + 1 : ℕ) : ℝ) ≤ 4 * Real.log (r : ℝ) := by
    push_cast; nlinarith
  have hcube : 4 * Real.log (r : ℝ) ≤ 16 * (Real.log (r : ℝ)) ^ (3 : ℕ) := by
    have hsq : (1 / 4 : ℝ) ≤ (Real.log (r : ℝ)) ^ (2 : ℕ) := by nlinarith
    have hpos : 0 < Real.log (r : ℝ) := by linarith
    calc 4 * Real.log (r : ℝ) = 16 * (1 / 4 : ℝ) * Real.log (r : ℝ) := by ring
      _ ≤ 16 * (Real.log (r : ℝ)) ^ (2 : ℕ) * Real.log (r : ℝ) := by gcongr
      _ = 16 * (Real.log (r : ℝ)) ^ (3 : ℕ) := by ring
  have h32 : Real.log (r : ℝ) ^ ((3 : ℝ) / 2) = Real.sqrt ((Real.log (r : ℝ)) ^ (3 : ℕ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1; norm_num
  rw [h32]
  calc Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ)
      ≤ Real.sqrt (16 * (Real.log (r : ℝ)) ^ (3 : ℕ)) := Real.sqrt_le_sqrt (hnatLog.trans hcube)
    _ = Real.sqrt 16 * Real.sqrt ((Real.log (r : ℝ)) ^ (3 : ℕ)) := Real.sqrt_mul (by norm_num) _
    _ = 4 * Real.sqrt ((Real.log (r : ℝ)) ^ (3 : ℕ)) := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Theorem `thm:R_B_devision` (`main.tex:393-403`):
any always-connected temporal graph on `n ≥ 2` vertices whose underlying graph admits a strict
`(r, b)`-division (`r ≥ 2`, `b ≥ 1`) can be explored by `b` agents in
`O(n * r^(1/2) * b^3 * Δ^(3/2) * (log r)^(3/2) + n^2 / r)` snapshots. -/
theorem exploration_of_strictDivision_multi_agent (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] {T r b : ℕ} (G : TemporalGraph V T)
        (D : RBDivision G.underlying r b),
        2 ≤ Fintype.card V →
        2 ≤ r →
        1 ≤ b →
        G.IsAlwaysConnected →
        D.IsStrict c →
        C * ((Fintype.card V : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 3 *
            (G.avgDegree ^ ((3 : ℝ) / 2)) * (Real.log (r : ℝ) ^ ((3 : ℝ) / 2)) +
          (Fintype.card V : ℝ) ^ 2 / (r : ℝ)) ≤ (T : ℝ) →
        G.IsExplorableBy b := by
  obtain ⟨C₀, hC₀_pos, hsharp⟩ := exploration_of_strictDivision_multi_agent_sharp.{u} c hc
  refine ⟨4 * C₀, by linarith, ?_⟩
  intro V _ T r b G D hn2 hr2 hb1 hconn hstrict hT
  have hT_pos : 1 ≤ T := by
    have hlog_pos : 0 < Real.log (r : ℝ) := Real.log_pos (by exact_mod_cast hr2)
    have := G.avgDegree_nonneg
    exact one_le_of_pos_le_natCast (by positivity) hT
  have hΔ1 : 1 ≤ G.avgDegree := hconn.one_le_avgDegree hT_pos hn2
  have hΔ_le : Real.sqrt G.avgDegree ≤ G.avgDegree ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hΔ1 (by norm_num)
  have hlog_le := sqrt_natLog_le_four_log_rpow32 hr2
  apply hsharp G D hn2 (by omega) hb1 hconn hstrict
  have h1 : (Fintype.card V : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 3 * Real.sqrt G.avgDegree *
      Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) ≤
      4 * ((Fintype.card V : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 3 *
        (G.avgDegree ^ ((3 : ℝ) / 2)) * (Real.log (r : ℝ) ^ ((3 : ℝ) / 2))) := by
    have hnn : 0 ≤ (Fintype.card V : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 3 := by positivity
    have hmul : Real.sqrt G.avgDegree * Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) ≤
        4 * (G.avgDegree ^ ((3 : ℝ) / 2) * (Real.log (r : ℝ) ^ ((3 : ℝ) / 2))) := by
      have h := mul_le_mul hΔ_le hlog_le (Real.sqrt_nonneg _)
        (Real.rpow_nonneg G.avgDegree_nonneg _)
      linarith
    calc _ = ((Fintype.card V : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 3) *
              (Real.sqrt G.avgDegree * Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ)) := by ring
      _ ≤ ((Fintype.card V : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 3) *
              (4 * (G.avgDegree ^ ((3 : ℝ) / 2) * (Real.log (r : ℝ) ^ ((3 : ℝ) / 2)))) :=
            mul_le_mul_of_nonneg_left hmul hnn
      _ = _ := by ring
  have h2 : (Fintype.card V : ℝ) ^ 2 / (r : ℝ) ≤ 4 * ((Fintype.card V : ℝ) ^ 2 / (r : ℝ)) := by
    have : 0 ≤ (Fintype.card V : ℝ) ^ 2 / (r : ℝ) := by positivity
    linarith
  calc C₀ * ((Fintype.card V : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 3 *
          Real.sqrt G.avgDegree * Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) +
        (Fintype.card V : ℝ) ^ 2 / (r : ℝ))
      ≤ C₀ * (4 * ((Fintype.card V : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 3 *
            (G.avgDegree ^ ((3 : ℝ) / 2)) * (Real.log (r : ℝ) ^ ((3 : ℝ) / 2)) +
          (Fintype.card V : ℝ) ^ 2 / (r : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hC₀_pos)
        linarith
    _ = 4 * C₀ * ((Fintype.card V : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 3 *
          (G.avgDegree ^ ((3 : ℝ) / 2)) * (Real.log (r : ℝ) ^ ((3 : ℝ) / 2)) +
        (Fintype.card V : ℝ) ^ 2 / (r : ℝ)) := by ring
    _ ≤ (T : ℝ) := hT

/-- Sharp single-agent exploration from a strict `(r, b)`-division via Lemma 2.2:
`O(n * r^(1/2) * b^4 * √Δ * √(Nat.log 2 r + 1) * log n + n^2 * b * log n / r)`.
This sharp form preserves the `√(Nat.log 2 r + 1) * log n = O(log^(3/2) n)` logarithmic factor
needed for constant-width temporal grids (`main.tex:457-459`). -/
theorem exploration_of_strictDivision_single_agent_sharp (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] {T r b : ℕ} (G : TemporalGraph V T)
        (D : RBDivision G.underlying r b),
        2 ≤ Fintype.card V →
        1 ≤ r →
        1 ≤ b →
        G.IsAlwaysConnected →
        D.IsStrict c →
        C * ((Fintype.card V : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 4 *
            Real.sqrt G.avgDegree * Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) *
            Real.log (Fintype.card V : ℝ) +
          (Fintype.card V : ℝ) ^ 2 * (b : ℝ) * Real.log (Fintype.card V : ℝ) / (r : ℝ)) ≤
          (T : ℝ) →
        G.IsSingleAgentExplorable := by
  obtain ⟨C₀, hC₀_pos, hmulti⟩ := exploration_of_strictDivision_multi_agent_sharp.{u} c hc
  refine ⟨3 * (C₀ + 2), by linarith, ?_⟩
  intro V _ T r b G D hn2 hr1 hb1 hconn hstrict hT
  set n := Fintype.card V
  have hT_pos : 1 ≤ T := by
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have := G.avgDegree_nonneg
    exact one_le_of_pos_le_natCast (by positivity) hT
  have hΔ1 : 1 ≤ G.avgDegree := hconn.one_le_avgDegree hT_pos hn2
  set Lreal : ℝ := C₀ * ((n : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 3 *
    Real.sqrt G.avgDegree * Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) +
    (n : ℝ) ^ 2 / (r : ℝ))
  set L : ℕ := Nat.ceil Lreal
  have hLreal_nn : 0 ≤ Lreal := by
    have := G.avgDegree_nonneg; positivity
  have hL_ge : Lreal ≤ (L : ℝ) := Nat.le_ceil Lreal
  have hL_le : (L : ℝ) ≤ Lreal + 1 := le_of_lt (Nat.ceil_lt_add_one hLreal_nn)
  have hslice_exp : ∀ (a : ℕ) (ha : a + L ≤ T), (G.slice a L ha).IsExplorableBy b := by
    intro a ha
    let Ga := G.slice a L ha
    have hleU : Ga.underlying ≤ G.underlying := G.underlying_slice_le a L ha
    let hDa : RBDivision Ga.underlying r b := D.ofLe hleU
    apply hmulti Ga hDa hn2 hr1 hb1 (hconn.slice a L ha) (hstrict.ofLe hleU)
    have havg : Ga.avgDegree ≤ G.avgDegree := G.avgDegree_slice_le a L ha
    calc C₀ * ((n : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 3 *
            Real.sqrt Ga.avgDegree * Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) +
          (n : ℝ) ^ 2 / (r : ℝ))
        ≤ Lreal := by
          dsimp [Lreal]
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hC₀_pos)
          have hsq : Real.sqrt Ga.avgDegree ≤ Real.sqrt G.avgDegree := Real.sqrt_le_sqrt havg
          have hpref : 0 ≤ (n : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 3 := by positivity
          have hpost : 0 ≤ Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) := Real.sqrt_nonneg _
          have hterm : (n : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 3 * Real.sqrt Ga.avgDegree *
              Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) ≤
              (n : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 3 * Real.sqrt G.avgDegree *
                Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) := by
            have h1 := mul_le_mul_of_nonneg_left hsq hpref
            exact mul_le_mul_of_nonneg_right h1 hpost
          linarith
      _ ≤ (L : ℝ) := hL_ge
  apply single_agent_of_multi_agent_exploration_asymp hb1 hn2 hconn hslice_exp
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hmain_ge_n : (n : ℝ) ≤ (n : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 3 *
      Real.sqrt G.avgDegree * Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) := by
    have hr1' : (1 : ℝ) ≤ Real.sqrt (r : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hr1)
    have hb3' : (1 : ℝ) ≤ (b : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hb1)
    have hΔ1' : (1 : ℝ) ≤ Real.sqrt G.avgDegree := Real.one_le_sqrt.mpr hΔ1
    have hL1' : (1 : ℝ) ≤ Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast (Nat.succ_pos _))
    calc (n : ℝ) = (n : ℝ) * 1 * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hLn_le : (L : ℝ) + (n : ℝ) ≤ (C₀ + 2) *
      ((n : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 3 * Real.sqrt G.avgDegree *
        Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) + (n : ℝ) ^ 2 / (r : ℝ)) := by
    have hB_nn : 0 ≤ (n : ℝ) ^ 2 / (r : ℝ) := by positivity
    dsimp [Lreal] at hL_le
    nlinarith
  calc 3 * ((L : ℝ) + (n : ℝ)) * (b : ℝ) * Real.log (n : ℝ)
      ≤ 3 * ((C₀ + 2) * ((n : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 3 * Real.sqrt G.avgDegree *
          Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) + (n : ℝ) ^ 2 / (r : ℝ))) *
          (b : ℝ) * Real.log (n : ℝ) := by
        have hfac : 0 ≤ (b : ℝ) * Real.log (n : ℝ) := by positivity
        have h1 : 3 * ((L : ℝ) + (n : ℝ)) ≤ 3 * ((C₀ + 2) *
            ((n : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 3 * Real.sqrt G.avgDegree *
              Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) + (n : ℝ) ^ 2 / (r : ℝ))) := by linarith
        have h2 := mul_le_mul_of_nonneg_right h1 hfac
        linarith
    _ = 3 * (C₀ + 2) * ((n : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 4 * Real.sqrt G.avgDegree *
          Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) * Real.log (n : ℝ) +
        (n : ℝ) ^ 2 * (b : ℝ) * Real.log (n : ℝ) / (r : ℝ)) := by ring
    _ ≤ (T : ℝ) := hT

/-- Repaired Theorem `thm:r_b_one_agent` (`main.tex:405-412`):
applying Lemma 2.2 to Theorem `thm:R_B_devision` yields single-agent exploration in
`O(n * r^(1/2) * b^4 * Δ^(3/2) * (log r)^(3/2) * log n + n^2 * b * log n / r)` snapshots
(the factor `b` on the second term arises from multiplying `n^2 / r` by `b * log n` in Lemma 2.2;
see `README.md`, Formalization Notes). -/
theorem exploration_of_strictDivision_single_agent (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] {T r b : ℕ} (G : TemporalGraph V T)
        (D : RBDivision G.underlying r b),
        2 ≤ Fintype.card V →
        2 ≤ r →
        1 ≤ b →
        G.IsAlwaysConnected →
        D.IsStrict c →
        C * ((Fintype.card V : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 4 *
            (G.avgDegree ^ ((3 : ℝ) / 2)) * (Real.log (r : ℝ) ^ ((3 : ℝ) / 2)) *
            Real.log (Fintype.card V : ℝ) +
          (Fintype.card V : ℝ) ^ 2 * (b : ℝ) * Real.log (Fintype.card V : ℝ) / (r : ℝ)) ≤
          (T : ℝ) →
        G.IsSingleAgentExplorable := by
  obtain ⟨C₀, hC₀_pos, hsharp⟩ := exploration_of_strictDivision_single_agent_sharp.{u} c hc
  refine ⟨4 * C₀, by linarith, ?_⟩
  intro V _ T r b G D hn2 hr2 hb1 hconn hstrict hT
  have hT_pos : 1 ≤ T := by
    have hlogr : 0 < Real.log (r : ℝ) := Real.log_pos (by exact_mod_cast hr2)
    have hlogn : 0 < Real.log (Fintype.card V : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have := G.avgDegree_nonneg
    exact one_le_of_pos_le_natCast (by positivity) hT
  have hΔ1 : 1 ≤ G.avgDegree := hconn.one_le_avgDegree hT_pos hn2
  have hΔ_le : Real.sqrt G.avgDegree ≤ G.avgDegree ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hΔ1 (by norm_num)
  have hlog_le := sqrt_natLog_le_four_log_rpow32 hr2
  have hlogn_nn : 0 ≤ Real.log (Fintype.card V : ℝ) :=
    le_of_lt (Real.log_pos (by exact_mod_cast hn2))
  apply hsharp G D hn2 (by omega) hb1 hconn hstrict
  have h1 : (Fintype.card V : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 4 * Real.sqrt G.avgDegree *
      Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) * Real.log (Fintype.card V : ℝ) ≤
      4 * ((Fintype.card V : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 4 *
        (G.avgDegree ^ ((3 : ℝ) / 2)) * (Real.log (r : ℝ) ^ ((3 : ℝ) / 2)) *
        Real.log (Fintype.card V : ℝ)) := by
    have hpref : 0 ≤ (Fintype.card V : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 4 := by positivity
    have hmul : Real.sqrt G.avgDegree * Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) ≤
        4 * (G.avgDegree ^ ((3 : ℝ) / 2) * (Real.log (r : ℝ) ^ ((3 : ℝ) / 2))) := by
      have h := mul_le_mul hΔ_le hlog_le (Real.sqrt_nonneg _)
        (Real.rpow_nonneg G.avgDegree_nonneg _)
      linarith
    calc _ = ((Fintype.card V : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 4) *
              (Real.sqrt G.avgDegree * Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ)) *
              Real.log (Fintype.card V : ℝ) := by ring
      _ ≤ ((Fintype.card V : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 4) *
              (4 * (G.avgDegree ^ ((3 : ℝ) / 2) * (Real.log (r : ℝ) ^ ((3 : ℝ) / 2)))) *
              Real.log (Fintype.card V : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul hpref) hlogn_nn
      _ = _ := by ring
  have h2_nn : 0 ≤
    (Fintype.card V : ℝ) ^ 2 * (b : ℝ) * Real.log (Fintype.card V : ℝ) / (r : ℝ) := by
    positivity
  calc C₀ * ((Fintype.card V : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 4 *
          Real.sqrt G.avgDegree * Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) *
          Real.log (Fintype.card V : ℝ) +
        (Fintype.card V : ℝ) ^ 2 * (b : ℝ) * Real.log (Fintype.card V : ℝ) / (r : ℝ))
      ≤ C₀ * (4 * ((Fintype.card V : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 4 *
            (G.avgDegree ^ ((3 : ℝ) / 2)) * (Real.log (r : ℝ) ^ ((3 : ℝ) / 2)) *
            Real.log (Fintype.card V : ℝ) +
          (Fintype.card V : ℝ) ^ 2 * (b : ℝ) * Real.log (Fintype.card V : ℝ) / (r : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hC₀_pos)
        linarith
    _ = 4 * C₀ * _ := by ring
    _ ≤ (T : ℝ) := hT

/-- Exact literal bound of Theorem `thm:r_b_one_agent` (`main.tex:405-408`) under the balanced
parameter regime `n ≤ r^(3/2) * b^3` (which holds in every Section 4 application: `r ≈ n^(2/3)`):
in this regime `n^2 * b * log n / r` is absorbed by `n * r^(1/2) * b^4 * Δ^(3/2) * (log r)^(3/2) *
log n`, recovering `O(n * r^(1/2) * b^4 * Δ^(3/2) * (log r)^(3/2) * log n + n^2 * log n / r)`. -/
theorem exploration_of_strictDivision_single_agent_literal (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] {T r b : ℕ} (G : TemporalGraph V T)
        (D : RBDivision G.underlying r b),
        2 ≤ Fintype.card V →
        2 ≤ r →
        1 ≤ b →
        (Fintype.card V : ℝ) ≤ (r : ℝ) ^ ((3 : ℝ) / 2) * (b : ℝ) ^ 3 →
        G.IsAlwaysConnected →
        D.IsStrict c →
        C * ((Fintype.card V : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 4 *
            (G.avgDegree ^ ((3 : ℝ) / 2)) * (Real.log (r : ℝ) ^ ((3 : ℝ) / 2)) *
            Real.log (Fintype.card V : ℝ) +
          (Fintype.card V : ℝ) ^ 2 * Real.log (Fintype.card V : ℝ) / (r : ℝ)) ≤
          (T : ℝ) →
        G.IsSingleAgentExplorable := by
  obtain ⟨C₀, hC₀_pos, hrep⟩ := exploration_of_strictDivision_single_agent.{u} c hc
  refine ⟨5 * C₀, by linarith, ?_⟩
  intro V _ T r b G D hn2 hr2 hb1 hbal hconn hstrict hT
  set n := Fintype.card V
  have hT_pos : 1 ≤ T := by
    have hlogr : 0 < Real.log (r : ℝ) := Real.log_pos (by exact_mod_cast hr2)
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have := G.avgDegree_nonneg
    exact one_le_of_pos_le_natCast (by positivity) hT
  have hΔ1 : 1 ≤ G.avgDegree := hconn.one_le_avgDegree hT_pos hn2
  have hΔ32 : (1 : ℝ) ≤ G.avgDegree ^ ((3 : ℝ) / 2) := Real.one_le_rpow hΔ1 (by norm_num)
  have hlogr : (1 / 2 : ℝ) ≤ Real.log (r : ℝ) := by
    have h12 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h; exact h
    exact h12.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hr2))
  have hlogr32 : (1 / 4 : ℝ) ≤ Real.log (r : ℝ) ^ ((3 : ℝ) / 2) := by
    have h1 : ((1 / 2 : ℝ) ^ ((3 : ℝ) / 2)) ≤ Real.log (r : ℝ) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow (by norm_num) hlogr (by norm_num)
    have hsq : ((1 / 4 : ℝ)) ^ 2 ≤ ((1 / 2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 := by
      rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hnn := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) ((3 : ℝ) / 2)
    exact le_trans (by by_contra hlt; push Not at hlt; nlinarith) h1
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr32 : (r : ℝ) ^ ((3 : ℝ) / 2) = (r : ℝ) * Real.sqrt (r : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (le_of_lt hr_pos) (by norm_num)]
    congr 1; norm_num
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := le_of_lt (Real.log_pos (by exact_mod_cast hn2))
  have habsorb : (n : ℝ) ^ 2 * (b : ℝ) * Real.log (n : ℝ) / (r : ℝ) ≤
      4 * ((n : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 4 *
        (G.avgDegree ^ ((3 : ℝ) / 2)) * (Real.log (r : ℝ) ^ ((3 : ℝ) / 2)) *
        Real.log (n : ℝ)) := by
    have hstep1 : (n : ℝ) ^ 2 * (b : ℝ) / (r : ℝ) ≤ (n : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 4 := by
      rw [div_le_iff₀ hr_pos]
      rw [hr32] at hbal
      calc (n : ℝ) ^ 2 * (b : ℝ) = (n : ℝ) * (b : ℝ) * (n : ℝ) := by ring
        _ ≤ (n : ℝ) * (b : ℝ) * ((r : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left hbal (by positivity)
        _ = (n : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 4 * (r : ℝ) := by ring
    have hstep2 : (n : ℝ) ^ 2 * (b : ℝ) * Real.log (n : ℝ) / (r : ℝ) ≤
        (n : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 4 * Real.log (n : ℝ) := by
      calc (n : ℝ) ^ 2 * (b : ℝ) * Real.log (n : ℝ) / (r : ℝ)
          = ((n : ℝ) ^ 2 * (b : ℝ) / (r : ℝ)) * Real.log (n : ℝ) := by ring
        _ ≤ ((n : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 4) * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_right hstep1 hlogn_nn
    have hstep3 : (1 : ℝ) ≤
      4 * (G.avgDegree ^ ((3 : ℝ) / 2) * Real.log (r : ℝ) ^ ((3 : ℝ) / 2)) := by
      have : (1 / 4 : ℝ) ≤ G.avgDegree ^ ((3 : ℝ) / 2) * Real.log (r : ℝ) ^ ((3 : ℝ) / 2) := by
        calc (1 / 4 : ℝ) = 1 * (1 / 4 : ℝ) := by ring
          _ ≤ G.avgDegree ^ ((3 : ℝ) / 2) * Real.log (r : ℝ) ^ ((3 : ℝ) / 2) := by gcongr
      linarith
    calc (n : ℝ) ^ 2 * (b : ℝ) * Real.log (n : ℝ) / (r : ℝ)
        ≤ ((n : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 4 * Real.log (n : ℝ)) * 1 := by linarith
      _ ≤ ((n : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 4 * Real.log (n : ℝ)) *
            (4 * (G.avgDegree ^ ((3 : ℝ) / 2) * Real.log (r : ℝ) ^ ((3 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left hstep3 (by positivity)
      _ = _ := by ring
  apply hrep G D hn2 hr2 hb1 hconn hstrict
  have hterm2_nn : 0 ≤ (n : ℝ) ^ 2 * Real.log (n : ℝ) / (r : ℝ) := by positivity
  calc C₀ * ((n : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 4 *
          (G.avgDegree ^ ((3 : ℝ) / 2)) * (Real.log (r : ℝ) ^ ((3 : ℝ) / 2)) *
          Real.log (n : ℝ) +
        (n : ℝ) ^ 2 * (b : ℝ) * Real.log (n : ℝ) / (r : ℝ))
      ≤ C₀ * (5 * ((n : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 4 *
            (G.avgDegree ^ ((3 : ℝ) / 2)) * (Real.log (r : ℝ) ^ ((3 : ℝ) / 2)) *
            Real.log (n : ℝ) +
          (n : ℝ) ^ 2 * Real.log (n : ℝ) / (r : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hC₀_pos)
        linarith
    _ = 5 * C₀ * _ := by ring
    _ ≤ (T : ℝ) := hT

end RegionExploration

end Papers.arxiv_2602_19657
end
