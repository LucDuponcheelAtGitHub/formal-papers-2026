module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thieu Khang Nguyen, Thu Huong Dang,
   Truong-Son Hy, "A Hybrid Matheuristic Framework for the Chinese Postman Problem with
   Load-Dependent Costs", arXiv:2607.22542v1, https://arxiv.org/abs/2607.22542. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.WeightedGraph.Metric

import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

/-!
# Chinese Postman Problem with Load-Dependent Costs: Core Definitions

Core definitions, weighted shortest-path distances, first-traversal-is-service walk semantics,
and `m`-segment tour structures for the Chinese Postman Problem with load-dependent costs (CPP-LC),
corresponding to Sections 2.1–2.2 of Thieu Khang Nguyen, Thu Huong Dang, and Truong-Son Hy,
*"A Hybrid Matheuristic Framework for the Chinese Postman Problem with Load-Dependent Costs"*
(`arXiv:2607.22542v1`, `main.tex`).

## Main declarations

- **Instance data and weighted distance metric**:
  - `Papers.arxiv_2607_22542.CppLcInstance`: graph `G`, depot vertex, nonnegative edge lengths
    `len`, nonnegative edge demands `demand`, and nonnegative vehicle curb weight `curbWeight`.
  - `Papers.arxiv_2607_22542.CppLcInstance.adjLen`,
    `Papers.arxiv_2607_22542.CppLcInstance.totalDemand`,
    `Papers.arxiv_2607_22542.CppLcInstance.deadheadCost`,
    `Papers.arxiv_2607_22542.CppLcInstance.serviceCost`,
    `Papers.arxiv_2607_22542.CppLcInstance.shortestDist`, together with metric properties and
    geodesic simple-path attainment (`exists_isPath_weight_eq_shortestDist`).
- **Closed-walk traversal semantics**:
  - `Papers.arxiv_2607_22542.IsCoveringTour`: closed walks traversing every edge of `G`.
  - `Papers.arxiv_2607_22542.walkTraversalAux`,
    `Papers.arxiv_2607_22542.CppLcInstance.walkTraversal`,
    `Papers.arxiv_2607_22542.CppLcInstance.walkCost`,
    `Papers.arxiv_2607_22542.CppLcInstance.walkFinalServed`,
    `Papers.arxiv_2607_22542.CppLcInstance.walkFinalLoad`, load conservation, coverage, cost
    nonnegativity, and covering walk existence (`exists_isCoveringTour`).
- **Segmented tour structure**:
  - `Papers.arxiv_2607_22542.SegmentedTour`,
    `Papers.arxiv_2607_22542.SegmentedTour.nextStart`,
    `Papers.arxiv_2607_22542.SegmentedTour.loadBefore`,
    `Papers.arxiv_2607_22542.SegmentedTour.loadAfter`,
    `Papers.arxiv_2607_22542.SegmentedTour.segmentedTourCost`.

## Source correspondence

Anchored to `main.tex`:
- Section 2.1 (`main.tex:176-186`, problem description): `CppLcInstance`, `totalDemand`,
  `deadheadCost`, `serviceCost`, `IsCoveringTour`, `walkTraversal`, `walkCost`.
- Section 2.2 (`main.tex:188-232`, `m`-segment partition and precedence): `SegmentedTour`,
  `SegmentedTour.loadBefore`, `SegmentedTour.loadAfter`, `SegmentedTour.segmentedTourCost`.

## Formalization Notes

`CppLcInstance` adds `curbWeight_nonneg : 0 ≤ curbWeight`, which is physically implicit in the
vehicle curb weight `W` (`main.tex`, line 180) and needed for nonnegative deadheading costs and
shortest-path well-definedness; see `README.md#formalization-notes` for all modeling notes and
compiled source discrepancies.
-/

public section

namespace Papers.arxiv_2607_22542

section Instance

variable {V : Type*} (G : SimpleGraph V)

/-- An instance of the Chinese Postman Problem with load-dependent costs (CPP-LC) on a simple
graph `G`: a depot vertex, nonnegative edge lengths `len`, nonnegative edge demands `demand`, and
nonnegative vehicle curb weight `curbWeight`. -/
@[ext]
structure CppLcInstance where
  /-- Depot vertex where every tour starts and ends. -/
  depot : V
  /-- Edge length function `d_e` on unordered vertex pairs. -/
  len : Sym2 V → ℝ
  /-- Edge demand function `q_e` on unordered vertex pairs. -/
  demand : Sym2 V → ℝ
  /-- Empty vehicle curb weight `W`. -/
  curbWeight : ℝ
  /-- Edge lengths are nonnegative on edges of `G`. -/
  len_nonneg : ∀ e ∈ G.edgeSet, 0 ≤ len e
  /-- Edge demands are nonnegative on edges of `G`. -/
  demand_nonneg : ∀ e ∈ G.edgeSet, 0 ≤ demand e
  /-- Vehicle curb weight is nonnegative. -/
  curbWeight_nonneg : 0 ≤ curbWeight

end Instance

namespace CppLcInstance

section BasicAPI

variable {V : Type*} {G : SimpleGraph V} (I : CppLcInstance G)

/-- Nonnegativity of `I.len s(u, v)` along an edge `G.Adj u v`. -/
lemma len_adj_nonneg {u v : V} (h : G.Adj u v) : 0 ≤ I.len s(u, v) := I.len_nonneg s(u, v) h

/-- Nonnegativity of `I.demand s(u, v)` along an edge `G.Adj u v`. -/
lemma demand_adj_nonneg {u v : V} (h : G.Adj u v) : 0 ≤ I.demand s(u, v) :=
  I.demand_nonneg s(u, v) h

/-- Deadheading cost `d_e (W + f)` for traversing edge `e` without servicing at remaining load
`remLoad`. -/
@[expose]
noncomputable def deadheadCost (e : Sym2 V) (remLoad : ℝ) : ℝ :=
  I.len e * (I.curbWeight + remLoad)

lemma deadheadCost_def (e : Sym2 V) (remLoad : ℝ) :
    I.deadheadCost e remLoad = I.len e * (I.curbWeight + remLoad) := rfl

/-- Deadheading cost is nonnegative when `e ∈ G.edgeSet` and `0 ≤ remLoad`. -/
lemma deadheadCost_nonneg {e : Sym2 V} (he : e ∈ G.edgeSet) {remLoad : ℝ} (hl : 0 ≤ remLoad) :
    0 ≤ I.deadheadCost e remLoad :=
  mul_nonneg (I.len_nonneg e he) (add_nonneg I.curbWeight_nonneg hl)

/-- Service cost `d_e (W + f - q_e / 2)` for servicing edge `e` at pre-traversal load
`remLoad`. -/
@[expose]
noncomputable def serviceCost (e : Sym2 V) (remLoad : ℝ) : ℝ :=
  I.len e * (I.curbWeight + remLoad - I.demand e / 2)

lemma serviceCost_def (e : Sym2 V) (remLoad : ℝ) :
    I.serviceCost e remLoad = I.len e * (I.curbWeight + remLoad - I.demand e / 2) := rfl

/-- Service cost is nonnegative when `e ∈ G.edgeSet` and `I.demand e ≤ remLoad`. -/
lemma serviceCost_nonneg {e : Sym2 V} (he : e ∈ G.edgeSet) {remLoad : ℝ}
    (hl : I.demand e ≤ remLoad) : 0 ≤ I.serviceCost e remLoad := by
  have hd : 0 ≤ I.demand e := I.demand_nonneg e he
  exact mul_nonneg (I.len_nonneg e he) (by linarith [I.curbWeight_nonneg])

/-- Symmetric nonnegative vertex-pair edge length weight on `G`, equal to `I.len s(u, v)` on
adjacent vertices and `0` otherwise. -/
@[expose]
noncomputable def adjLen [DecidableRel G.Adj] (u v : V) : ℝ :=
  if G.Adj u v then I.len s(u, v) else 0

lemma adjLen_def [DecidableRel G.Adj] (u v : V) :
    I.adjLen u v = if G.Adj u v then I.len s(u, v) else 0 := rfl

@[simp, grind =]
lemma adjLen_of_adj [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) :
    I.adjLen u v = I.len s(u, v) := by simp [adjLen, h]

@[simp, grind =]
lemma adjLen_of_not_adj [DecidableRel G.Adj] {u v : V} (h : ¬G.Adj u v) :
    I.adjLen u v = 0 := by simp [adjLen, h]

/-- `I.adjLen` is symmetric in its vertex arguments. -/
theorem adjLen_symm [DecidableRel G.Adj] (u v : V) : I.adjLen u v = I.adjLen v u := by
  by_cases h : G.Adj u v
  · rw [I.adjLen_of_adj h, I.adjLen_of_adj h.symm, Sym2.eq_swap]
  · rw [I.adjLen_of_not_adj h, I.adjLen_of_not_adj (fun h' ↦ h h'.symm)]

/-- `I.adjLen` is everywhere nonnegative. -/
theorem adjLen_nonneg [DecidableRel G.Adj] (u v : V) : 0 ≤ I.adjLen u v := by
  by_cases h : G.Adj u v
  · rw [I.adjLen_of_adj h]; exact I.len_adj_nonneg h
  · rw [I.adjLen_of_not_adj h]

/-- Total edge demand `Q = ∑_{e ∈ E} q_e` of a finite CPP-LC instance. -/
@[expose]
noncomputable def totalDemand [Fintype V] [DecidableRel G.Adj] : ℝ :=
  ∑ e ∈ G.edgeFinset, I.demand e

lemma totalDemand_def [Fintype V] [DecidableRel G.Adj] :
    I.totalDemand = ∑ e ∈ G.edgeFinset, I.demand e := rfl

/-- Total demand is nonnegative. -/
theorem totalDemand_nonneg [Fintype V] [DecidableRel G.Adj] : 0 ≤ I.totalDemand :=
  Finset.sum_nonneg fun e he ↦ I.demand_nonneg e (SimpleGraph.mem_edgeFinset.mp he)

end BasicAPI

section ShortestDist

variable {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] (I : CppLcInstance G)

/-- Shortest-path walk distance between two vertices under edge lengths `I.adjLen`. -/
@[expose]
noncomputable def shortestDist (u v : V) : ℝ := G.weightedDist I.adjLen u v

lemma shortestDist_def (u v : V) : I.shortestDist u v = G.weightedDist I.adjLen u v := rfl

/-- Shortest-path distance is nonnegative. -/
theorem shortestDist_nonneg (u v : V) : 0 ≤ I.shortestDist u v :=
  SimpleGraph.weightedDist_nonneg (fun _ _ _ ↦ I.adjLen_nonneg _ _) u v

/-- Shortest-path distance from any vertex to itself is `0`. -/
@[simp, grind =]
theorem shortestDist_self (u : V) : I.shortestDist u u = 0 :=
  SimpleGraph.weightedDist_self (fun _ _ _ ↦ I.adjLen_nonneg _ _) u

/-- Shortest-path distance is symmetric. -/
theorem shortestDist_symm (u v : V) : I.shortestDist u v = I.shortestDist v u :=
  SimpleGraph.weightedDist_symm I.adjLen_symm u v

/-- Triangle inequality for `shortestDist` on a connected graph. -/
theorem shortestDist_triangle (hG : G.Connected) (u v z : V) :
    I.shortestDist u z ≤ I.shortestDist u v + I.shortestDist v z :=
  SimpleGraph.weightedDist_triangle hG (fun _ _ _ ↦ I.adjLen_nonneg _ _) u v z

/-- Shortest-path distance between walk endpoints is at most the walk weight under `I.adjLen`. -/
theorem shortestDist_le_walk_weight {u v : V} (p : G.Walk u v) :
    I.shortestDist u v ≤ p.weight I.adjLen :=
  SimpleGraph.weightedDist_le_weight (fun _ _ _ ↦ I.adjLen_nonneg _ _) p

/-- On a finite connected graph with nonnegative (possibly zero) edge lengths, every pair of
vertices is joined by a simple path whose weight attains `I.shortestDist u v`. -/
theorem exists_isPath_weight_eq_shortestDist [Finite V] (hG : G.Connected) (u v : V) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.weight I.adjLen = I.shortestDist u v := by
  classical
  have hfin : Fintype V := Fintype.ofFinite V
  have hne : (Finset.univ : Finset (G.Path u v)).Nonempty := by
    obtain ⟨w⟩ := hG u v; exact ⟨w.toPath, Finset.mem_univ _⟩
  obtain ⟨p, -, hp_min⟩ := Finset.exists_min_image (Finset.univ : Finset (G.Path u v))
    (fun q ↦ (q : G.Walk u v).weight I.adjLen) hne
  refine ⟨p.1, p.2, le_antisymm ?_ (I.shortestDist_le_walk_weight p.1)⟩
  refine le_csInf ⟨p.1.weight I.adjLen, p.1, rfl⟩ fun _ ⟨q, hq⟩ ↦ hq ▸
    (hp_min q.toPath (Finset.mem_univ _)).trans (q.weight_bypass_le fun _ _ _ ↦ I.adjLen_nonneg _ _)

end ShortestDist

end CppLcInstance

section CoveringWalks

variable {V : Type*} {G : SimpleGraph V}

/-- A closed walk `w : G.Walk v₀ v₀` is a covering tour on `G` if every edge of `G` appears in
`w.edges`. -/
@[expose]
def IsCoveringTour (G : SimpleGraph V) (v₀ : V) (w : G.Walk v₀ v₀) : Prop :=
  ∀ e ∈ G.edgeSet, e ∈ w.edges

lemma isCoveringTour_def (G : SimpleGraph V) (v₀ : V) (w : G.Walk v₀ v₀) :
    IsCoveringTour G v₀ w = ∀ e ∈ G.edgeSet, e ∈ w.edges := rfl

lemma isCoveringTour_iff (G : SimpleGraph V) (v₀ : V) (w : G.Walk v₀ v₀) :
    IsCoveringTour G v₀ w ↔ ∀ e ∈ G.edgeSet, e ∈ w.edges := Iff.rfl

/-- Auxiliary state transition for traversing a list of darts under the first-traversal-is-service
semantics, tracking `(cost, served, remLoad)`. -/
@[expose]
noncomputable def walkTraversalAux [DecidableEq V] (I : CppLcInstance G) :
    ℝ × Finset (Sym2 V) × ℝ → List G.Dart → ℝ × Finset (Sym2 V) × ℝ
  | st, [] => st
  | (cost, served, remLoad), d :: ds =>
    if d.edge ∈ served then
      walkTraversalAux I (cost + I.deadheadCost d.edge remLoad, served, remLoad) ds
    else
      walkTraversalAux I
        (cost + I.serviceCost d.edge remLoad, insert d.edge served, remLoad - I.demand d.edge) ds

@[simp, grind =]
lemma walkTraversalAux_nil [DecidableEq V] (I : CppLcInstance G)
    (st : ℝ × Finset (Sym2 V) × ℝ) : walkTraversalAux I st [] = st := rfl

@[simp]
lemma walkTraversalAux_cons_mem [DecidableEq V] (I : CppLcInstance G)
    (cost : ℝ) (served : Finset (Sym2 V)) (remLoad : ℝ) {d : G.Dart}
    (hd : d.edge ∈ served) (ds : List G.Dart) :
    walkTraversalAux I (cost, served, remLoad) (d :: ds) =
      walkTraversalAux I (cost + I.deadheadCost d.edge remLoad, served, remLoad) ds := by
  change (if d.edge ∈ served then
      walkTraversalAux I (cost + I.deadheadCost d.edge remLoad, served, remLoad) ds
    else walkTraversalAux I (cost + I.serviceCost d.edge remLoad,
      insert d.edge served, remLoad - I.demand d.edge) ds) = _
  simp [hd]

@[simp]
lemma walkTraversalAux_cons_notMem [DecidableEq V] (I : CppLcInstance G)
    (cost : ℝ) (served : Finset (Sym2 V)) (remLoad : ℝ) {d : G.Dart}
    (hd : d.edge ∉ served) (ds : List G.Dart) :
    walkTraversalAux I (cost, served, remLoad) (d :: ds) =
      walkTraversalAux I (cost + I.serviceCost d.edge remLoad,
        insert d.edge served, remLoad - I.demand d.edge) ds := by
  change (if d.edge ∈ served then
      walkTraversalAux I (cost + I.deadheadCost d.edge remLoad, served, remLoad) ds
    else walkTraversalAux I (cost + I.serviceCost d.edge remLoad,
      insert d.edge served, remLoad - I.demand d.edge) ds) = _
  simp [hd]

lemma walkTraversalAux_append [DecidableEq V] (I : CppLcInstance G)
    (st : ℝ × Finset (Sym2 V) × ℝ) (ds₁ ds₂ : List G.Dart) :
    walkTraversalAux I st (ds₁ ++ ds₂) =
      walkTraversalAux I (walkTraversalAux I st ds₁) ds₂ := by
  induction ds₁ generalizing st with
  | nil => rfl
  | cons d ds₁ ih => rcases st with ⟨c, s, l⟩; by_cases hd : d.edge ∈ s <;> simp [hd, ih]

/-- Edges serviced during `walkTraversalAux` equal `served` united with the traversed dart edges. -/
lemma walkTraversalAux_served [DecidableEq V] (I : CppLcInstance G)
    (cost : ℝ) (served : Finset (Sym2 V)) (remLoad : ℝ) (ds : List G.Dart) :
    (walkTraversalAux I (cost, served, remLoad) ds).2.1 =
      served ∪ (ds.map SimpleGraph.Dart.edge).toFinset := by
  induction ds generalizing cost served remLoad with
  | nil => simp
  | cons d ds ih =>
    by_cases hd : d.edge ∈ served
    · rw [walkTraversalAux_cons_mem I cost served remLoad hd ds, ih]
      ext e; simp only [List.map_cons, List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
      exact ⟨fun h ↦ h.imp_right Or.inr,
        fun h ↦ h.elim Or.inl fun h' ↦ h'.elim (· ▸ Or.inl hd) Or.inr⟩
    · rw [walkTraversalAux_cons_notMem I cost served remLoad hd ds, ih]
      ext e; simp only [List.map_cons, List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
      tauto

private lemma walkTraversalAux_remLoad_add_sum_served [DecidableEq V] (I : CppLcInstance G)
    (cost : ℝ) (served : Finset (Sym2 V)) (remLoad : ℝ) (ds : List G.Dart) :
    (walkTraversalAux I (cost, served, remLoad) ds).2.2 +
        ∑ e ∈ (walkTraversalAux I (cost, served, remLoad) ds).2.1, I.demand e =
      remLoad + ∑ e ∈ served, I.demand e := by
  induction ds generalizing cost served remLoad with
  | nil => simp
  | cons d ds ih =>
    by_cases hd : d.edge ∈ served
    · rw [walkTraversalAux_cons_mem I cost served remLoad hd ds]; exact ih _ _ _
    · rw [walkTraversalAux_cons_notMem I cost served remLoad hd ds, ih, Finset.sum_insert hd]; ring

private lemma walkTraversalAux_cost_nonneg_of_eq [DecidableEq V] [Fintype V]
    [DecidableRel G.Adj] (I : CppLcInstance G)
    (cost : ℝ) (served : Finset (Sym2 V)) (remLoad : ℝ) (ds : List G.Dart)
    (hc : 0 ≤ cost) (hs : served ⊆ G.edgeFinset)
    (hl : remLoad + ∑ e ∈ served, I.demand e = I.totalDemand) :
    0 ≤ (walkTraversalAux I (cost, served, remLoad) ds).1 := by
  induction ds generalizing cost served remLoad with
  | nil => simpa using hc
  | cons d ds ih =>
    have hrem_eq : remLoad = ∑ e ∈ G.edgeFinset \ served, I.demand e := by
      have hsplit := Finset.sum_sdiff hs (f := I.demand)
      rw [← I.totalDemand_def] at hsplit; linarith
    have hrem_nonneg : 0 ≤ remLoad := by
      rw [hrem_eq]
      exact Finset.sum_nonneg fun e he ↦
        I.demand_nonneg e (SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1)
    by_cases hd : d.edge ∈ served
    · rw [walkTraversalAux_cons_mem I cost served remLoad hd ds]
      exact ih _ served remLoad
        (add_nonneg hc (I.deadheadCost_nonneg d.edge_mem hrem_nonneg)) hs hl
    · have hd_sdiff : d.edge ∈ G.edgeFinset \ served :=
        Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr d.edge_mem, hd⟩
      have hd_le : I.demand d.edge ≤ remLoad := by
        rw [hrem_eq]
        exact Finset.single_le_sum (fun e he ↦
          I.demand_nonneg e (SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1)) hd_sdiff
      rw [walkTraversalAux_cons_notMem I cost served remLoad hd ds]
      refine ih _ (insert d.edge served) (remLoad - I.demand d.edge)
        (add_nonneg hc (I.serviceCost_nonneg d.edge_mem hd_le))
        (Finset.insert_subset (SimpleGraph.mem_edgeFinset.mpr d.edge_mem) hs) ?_
      rw [Finset.sum_insert hd]; linarith

/-- Traversing a walk whose edges all lie in `served` incurs pure deadheading cost at fixed load
`remLoad`. -/
lemma walkTraversalAux_of_forall_mem [DecidableEq V] [DecidableRel G.Adj]
    (I : CppLcInstance G) (cost : ℝ) (served : Finset (Sym2 V)) (remLoad : ℝ)
    {u v : V} (p : G.Walk u v) (hp : ∀ e ∈ p.edges, e ∈ served) :
    walkTraversalAux I (cost, served, remLoad) p.darts =
      (cost + p.weight I.adjLen * (I.curbWeight + remLoad), served, remLoad) := by
  induction p generalizing cost with
  | nil => simp
  | @cons a b c hadj p ih =>
    have hmem : s(a, b) ∈ served := hp s(a, b) (by simp)
    have hd_edge : (⟨(a, b), hadj⟩ : G.Dart).edge = s(a, b) := rfl
    rw [SimpleGraph.Walk.darts_cons,
      walkTraversalAux_cons_mem I cost served remLoad (hd_edge ▸ hmem),
      ih _ (fun e he ↦ hp e (by simp [he])), SimpleGraph.Walk.weight_cons,
      I.adjLen_of_adj hadj, hd_edge, I.deadheadCost_def]
    ring_nf

/-- Final traversal state `(cost, served, remLoad)` along `w.darts` starting from
`(0, ∅, I.totalDemand)`. -/
@[expose]
noncomputable def CppLcInstance.walkTraversal [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (I : CppLcInstance G) {u v : V} (w : G.Walk u v) : ℝ × Finset (Sym2 V) × ℝ :=
  walkTraversalAux I (0, ∅, I.totalDemand) w.darts

lemma CppLcInstance.walkTraversal_def [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (I : CppLcInstance G) {u v : V} (w : G.Walk u v) :
    I.walkTraversal w = walkTraversalAux I (0, ∅, I.totalDemand) w.darts := rfl

/-- Total load-dependent traversal cost of walk `w` under first-traversal-is-service semantics. -/
@[expose]
noncomputable def CppLcInstance.walkCost [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (I : CppLcInstance G) {u v : V} (w : G.Walk u v) : ℝ := (I.walkTraversal w).1

lemma CppLcInstance.walkCost_def [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (I : CppLcInstance G) {u v : V} (w : G.Walk u v) :
    I.walkCost w = (I.walkTraversal w).1 := rfl

/-- Set of edges serviced during the traversal of walk `w`. -/
@[expose]
noncomputable def CppLcInstance.walkFinalServed [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (I : CppLcInstance G) {u v : V} (w : G.Walk u v) : Finset (Sym2 V) :=
  (I.walkTraversal w).2.1

lemma CppLcInstance.walkFinalServed_def [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (I : CppLcInstance G) {u v : V} (w : G.Walk u v) :
    I.walkFinalServed w = (I.walkTraversal w).2.1 := rfl

/-- Vehicle payload remaining at the end of walk `w`. -/
@[expose]
noncomputable def CppLcInstance.walkFinalLoad [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (I : CppLcInstance G) {u v : V} (w : G.Walk u v) : ℝ := (I.walkTraversal w).2.2

lemma CppLcInstance.walkFinalLoad_def [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (I : CppLcInstance G) {u v : V} (w : G.Walk u v) :
    I.walkFinalLoad w = (I.walkTraversal w).2.2 := rfl

/-- Load conservation along any walk: remaining load plus serviced edge demands equals
`I.totalDemand`. -/
theorem CppLcInstance.walkTraversal_remLoad_add_sum_served [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (I : CppLcInstance G) {u v : V} (w : G.Walk u v) :
    I.walkFinalLoad w + ∑ e ∈ I.walkFinalServed w, I.demand e = I.totalDemand := by
  rw [CppLcInstance.walkFinalLoad_def, CppLcInstance.walkFinalServed_def,
    CppLcInstance.walkTraversal_def]
  simpa using walkTraversalAux_remLoad_add_sum_served I 0 ∅ I.totalDemand w.darts

/-- A covering closed walk services every edge of `G`. -/
theorem CppLcInstance.walkFinalServed_eq_edgeFinset_of_isCoveringTour [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (I : CppLcInstance G) {v₀ : V} {w : G.Walk v₀ v₀}
    (hw : IsCoveringTour G v₀ w) : I.walkFinalServed w = G.edgeFinset := by
  rw [CppLcInstance.walkFinalServed_def, CppLcInstance.walkTraversal_def, walkTraversalAux_served]
  ext e; simp only [Finset.empty_union, List.mem_toFinset, List.mem_map, SimpleGraph.mem_edgeFinset]
  exact ⟨fun ⟨d, _, hd⟩ ↦ hd ▸ d.edge_mem, fun he ↦
    by have hed := hw e he; rwa [SimpleGraph.Walk.edges_eq_map_darts, List.mem_map] at hed⟩

/-- A covering closed walk finishes with zero remaining vehicle load. -/
theorem CppLcInstance.walkFinalLoad_eq_zero_of_isCoveringTour [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (I : CppLcInstance G) {v₀ : V} {w : G.Walk v₀ v₀}
    (hw : IsCoveringTour G v₀ w) : I.walkFinalLoad w = 0 := by
  have hcons := I.walkTraversal_remLoad_add_sum_served w
  rw [I.walkFinalServed_eq_edgeFinset_of_isCoveringTour hw, ← I.totalDemand_def] at hcons; linarith

/-- The traversal cost of any walk is nonnegative. -/
theorem CppLcInstance.walkCost_nonneg [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (I : CppLcInstance G) {u v : V} (w : G.Walk u v) : 0 ≤ I.walkCost w := by
  rw [CppLcInstance.walkCost_def, CppLcInstance.walkTraversal_def]
  exact walkTraversalAux_cost_nonneg_of_eq I 0 ∅ I.totalDemand w.darts le_rfl
    (Finset.empty_subset _) (by simp)

/-- Every finite connected graph admits a covering closed walk starting and ending at any given
vertex `v₀`. -/
theorem exists_isCoveringTour [Finite V] (hG : G.Connected) (v₀ : V) :
    ∃ w : G.Walk v₀ v₀, IsCoveringTour G v₀ w := by
  classical
  have hfin : Fintype V := Fintype.ofFinite V
  have hsub : ∀ s : Finset (Sym2 V),
      (↑s : Set (Sym2 V)) ⊆ G.edgeSet → ∃ w : G.Walk v₀ v₀, ∀ e ∈ s, e ∈ w.edges := by
    intro s; induction s using Finset.induction with
    | empty => intro _; exact ⟨SimpleGraph.Walk.nil, by simp⟩
    | @insert e s he ih =>
      intro hsub
      obtain ⟨w₁, hw₁⟩ := ih (Set.Subset.trans
        (Finset.coe_subset.mpr (Finset.subset_insert e s)) hsub)
      have heG : e ∈ G.edgeSet := hsub (Finset.mem_coe.mpr (Finset.mem_insert_self e s))
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := heG; obtain ⟨p⟩ := hG v₀ u
        let loop : G.Walk v₀ v₀ :=
          p.append (SimpleGraph.Walk.cons hadj (SimpleGraph.Walk.cons hadj.symm p.reverse))
        refine ⟨w₁.append loop, fun e' he' ↦ ?_⟩
        rw [SimpleGraph.Walk.edges_append, List.mem_append]
        rcases Finset.mem_insert.mp he' with rfl | he_s
        · exact Or.inr (by simp [loop])
        · exact Or.inl (hw₁ e' he_s)
  obtain ⟨w, hw⟩ := hsub G.edgeFinset (by simp)
  exact ⟨w, fun e he ↦ hw e (SimpleGraph.mem_edgeFinset.mpr he)⟩

end CoveringWalks

section SegmentedTours

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

/-- A segmented tour representation of a covering route on a nonempty-edge finite graph `G`:
an injective enumeration `serviceDart` of all `m = G.edgeFinset.card` edges as oriented darts
(starting at `I.depot`), together with a deadheading walk after each serviced edge whose edges have
already been serviced in the same or an earlier segment. -/
structure SegmentedTour (I : CppLcInstance G) (hm : 0 < G.edgeFinset.card) where
  /-- Oriented service darts for each segment `0, ..., m - 1`. -/
  serviceDart : Fin G.edgeFinset.card → G.Dart
  /-- Distinct segments service distinct edges of `G`. -/
  edge_injective : Function.Injective (fun k ↦ (serviceDart k).edge)
  /-- The first serviced edge begins at the depot. -/
  fst_zero : (serviceDart ⟨0, hm⟩).fst = I.depot
  /-- Deadheading walk from the end of segment `k` to the start of segment `k + 1` (or back to
  the depot when `k + 1 = m`). -/
  deadheadWalk : ∀ k : Fin G.edgeFinset.card,
    G.Walk (serviceDart k).snd
      (if h : k.val + 1 < G.edgeFinset.card then
        (serviceDart ⟨k.val + 1, h⟩).fst
      else I.depot)
  /-- Precedence constraint: every edge deadheaded in segment `k` was serviced in segment
  `l ≤ k`. -/
  deadhead_mem_prefix : ∀ (k : Fin G.edgeFinset.card) {e : Sym2 V},
    e ∈ (deadheadWalk k).edges → ∃ l ≤ k, e = (serviceDart l).edge

namespace SegmentedTour

variable {I : CppLcInstance G} {hm : 0 < G.edgeFinset.card}

/-- Target start vertex following the deadheading walk of segment `k`. -/
@[expose]
def nextStart (S : SegmentedTour I hm) (k : Fin G.edgeFinset.card) : V :=
  if h : k.val + 1 < G.edgeFinset.card then
    (S.serviceDart ⟨k.val + 1, h⟩).fst
  else I.depot

lemma nextStart_def (S : SegmentedTour I hm) (k : Fin G.edgeFinset.card) :
    S.nextStart k =
      if h : k.val + 1 < G.edgeFinset.card then (S.serviceDart ⟨k.val + 1, h⟩).fst
      else I.depot := rfl

lemma nextStart_of_lt (S : SegmentedTour I hm) {k : Fin G.edgeFinset.card}
    (h : k.val + 1 < G.edgeFinset.card) :
    S.nextStart k = (S.serviceDart ⟨k.val + 1, h⟩).fst := by
  simp [nextStart_def S, h]

lemma nextStart_of_not_lt (S : SegmentedTour I hm) {k : Fin G.edgeFinset.card}
    (h : ¬k.val + 1 < G.edgeFinset.card) : S.nextStart k = I.depot := by
  simp [nextStart_def S, h]

/-- The `serviceDart` edges biject onto `G.edgeFinset`. -/
theorem image_serviceDart_edge_eq [DecidableEq V] (S : SegmentedTour I hm) :
    Finset.univ.image (fun k ↦ (S.serviceDart k).edge) = G.edgeFinset := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · rintro _ he; rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
    exact SimpleGraph.mem_edgeFinset.mpr (S.serviceDart k).edge_mem
  · rw [Finset.card_image_of_injective _ S.edge_injective, Finset.card_fin]

/-- Every edge of `G` is serviced at a unique segment index. -/
theorem mem_image_serviceDart_edge (S : SegmentedTour I hm) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ k : Fin G.edgeFinset.card, (S.serviceDart k).edge = e := by
  classical
  have he' : e ∈ Finset.univ.image (fun k ↦ (S.serviceDart k).edge) := by
    rw [S.image_serviceDart_edge_eq]; exact SimpleGraph.mem_edgeFinset.mpr he
  rcases Finset.mem_image.mp he' with ⟨k, _, hk⟩; exact ⟨k, hk⟩

/-- Sum of demands over all serviced darts equals `I.totalDemand`. -/
theorem sum_demand_serviceDart (S : SegmentedTour I hm) :
    ∑ k : Fin G.edgeFinset.card, I.demand (S.serviceDart k).edge = I.totalDemand := by
  classical
  rw [I.totalDemand_def]; conv_rhs => rw [← S.image_serviceDart_edge_eq]
  symm; rw [Finset.sum_image]; exact fun _ _ _ _ hab ↦ S.edge_injective hab

/-- Vehicle payload immediately before servicing segment `k`. -/
@[expose]
noncomputable def loadBefore (S : SegmentedTour I hm) (k : Fin G.edgeFinset.card) : ℝ :=
  I.totalDemand - ∑ l ∈ Finset.univ.filter (· < k), I.demand (S.serviceDart l).edge

lemma loadBefore_def (S : SegmentedTour I hm) (k : Fin G.edgeFinset.card) :
    S.loadBefore k =
      I.totalDemand - ∑ l ∈ Finset.univ.filter (· < k), I.demand (S.serviceDart l).edge := rfl

/-- Vehicle payload immediately after servicing segment `k` (during `S.deadheadWalk k`). -/
@[expose]
noncomputable def loadAfter (S : SegmentedTour I hm) (k : Fin G.edgeFinset.card) : ℝ :=
  I.totalDemand - ∑ l ∈ Finset.univ.filter (· ≤ k), I.demand (S.serviceDart l).edge

lemma loadAfter_def (S : SegmentedTour I hm) (k : Fin G.edgeFinset.card) :
    S.loadAfter k =
      I.totalDemand - ∑ l ∈ Finset.univ.filter (· ≤ k), I.demand (S.serviceDart l).edge := rfl

lemma loadBefore_zero (S : SegmentedTour I hm) :
    S.loadBefore ⟨0, hm⟩ = I.totalDemand := by
  have hempty : Finset.univ.filter (· < (⟨0, hm⟩ : Fin G.edgeFinset.card)) = ∅ := by
    ext l; simp [Fin.lt_def]
  rw [loadBefore_def, hempty, Finset.sum_empty, sub_zero]

lemma loadAfter_eq_loadBefore_sub (S : SegmentedTour I hm) (k : Fin G.edgeFinset.card) :
    S.loadAfter k = S.loadBefore k - I.demand (S.serviceDart k).edge := by
  have hfilt : Finset.univ.filter (· ≤ k) = insert k (Finset.univ.filter (· < k)) := by
    ext l; simp [le_iff_eq_or_lt, eq_comm]
  rw [loadAfter_def S, loadBefore_def S, hfilt, Finset.sum_insert (by simp)]; ring

lemma loadBefore_succ (S : SegmentedTour I hm) {k : Fin G.edgeFinset.card}
    (h : k.val + 1 < G.edgeFinset.card) : S.loadBefore ⟨k.val + 1, h⟩ = S.loadAfter k := by
  have hfilt :
      Finset.univ.filter (· < (⟨k.val + 1, h⟩ : Fin G.edgeFinset.card)) =
        Finset.univ.filter (· ≤ k) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Fin.lt_def, Fin.le_def]; exact Nat.lt_succ_iff
  rw [loadBefore_def, loadAfter_def, hfilt]

lemma loadAfter_nonneg (S : SegmentedTour I hm) (k : Fin G.edgeFinset.card) :
    0 ≤ S.loadAfter k := by
  rw [loadAfter_def, ← S.sum_demand_serviceDart]
  have hle :
      ∑ l ∈ Finset.univ.filter (· ≤ k), I.demand (S.serviceDart l).edge ≤
        ∑ l : Fin G.edgeFinset.card, I.demand (S.serviceDart l).edge :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun l _ _ ↦ I.demand_nonneg _ (S.serviceDart l).edge_mem
  linarith

lemma loadBefore_nonneg (S : SegmentedTour I hm) (k : Fin G.edgeFinset.card) :
    0 ≤ S.loadBefore k := by
  have hle := S.loadAfter_nonneg k; rw [S.loadAfter_eq_loadBefore_sub] at hle
  linarith [I.demand_nonneg _ (S.serviceDart k).edge_mem]

lemma demand_le_loadBefore (S : SegmentedTour I hm) (k : Fin G.edgeFinset.card) :
    I.demand (S.serviceDart k).edge ≤ S.loadBefore k := by
  have hle := S.loadAfter_nonneg k; rw [S.loadAfter_eq_loadBefore_sub] at hle; linarith

/-- Total cost of a segmented tour, summing service and deadheading costs across all `m`
segments. -/
@[expose]
noncomputable def segmentedTourCost (S : SegmentedTour I hm) : ℝ :=
  ∑ k : Fin G.edgeFinset.card,
    (I.serviceCost (S.serviceDart k).edge (S.loadBefore k) +
      (S.deadheadWalk k).weight I.adjLen * (I.curbWeight + S.loadAfter k))

lemma segmentedTourCost_def (S : SegmentedTour I hm) :
    S.segmentedTourCost =
      ∑ k : Fin G.edgeFinset.card,
        (I.serviceCost (S.serviceDart k).edge (S.loadBefore k) +
          (S.deadheadWalk k).weight I.adjLen * (I.curbWeight + S.loadAfter k)) := rfl

end SegmentedTour

end SegmentedTours

attribute [nolint defsWithUnderscore]
  CppLcInstance.depot CppLcInstance.len CppLcInstance.demand CppLcInstance.curbWeight
  CppLcInstance.deadheadCost CppLcInstance.serviceCost CppLcInstance.adjLen
  CppLcInstance.totalDemand CppLcInstance.shortestDist IsCoveringTour walkTraversalAux
  CppLcInstance.walkTraversal CppLcInstance.walkCost CppLcInstance.walkFinalServed
  CppLcInstance.walkFinalLoad SegmentedTour.serviceDart SegmentedTour.deadheadWalk
  SegmentedTour.nextStart SegmentedTour.loadBefore SegmentedTour.loadAfter
  SegmentedTour.segmentedTourCost

end Papers.arxiv_2607_22542
