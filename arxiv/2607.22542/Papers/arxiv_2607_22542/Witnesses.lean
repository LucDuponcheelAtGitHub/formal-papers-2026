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

public import Papers.arxiv_2607_22542.Defs

/-!
# Concrete Non-Degenerate CPP-LC Graph and Tour Witnesses

Explicit finite connected CPP-LC instances, covering walks, shortest-path evaluations, and
segmented tours on 3-vertex path, 3-vertex triangle (`K_3`), and 5-vertex 6-edge graphs,
corresponding to Sections 2.1–2.3 and Section 3 of Thieu Khang Nguyen, Thu Huong Dang, and
Truong-Son Hy,
*"A Hybrid Matheuristic Framework for the Chinese Postman Problem with Load-Dependent Costs"*
(`arXiv:2607.22542v1`, `main.tex`).

## Main declarations

- **Three-vertex path witness (`Fin 3`)**: `Papers.arxiv_2607_22542.pathThreeGraph`,
  `Papers.arxiv_2607_22542.pathThreeInstance`, `Papers.arxiv_2607_22542.pathThreeTour`,
  `Papers.arxiv_2607_22542.pathThreeInstance_walkCost_pathThreeTour`.
- **Non-uniform triangle witness (`K_3` on `Fin 3`)**:
  `Papers.arxiv_2607_22542.triangleGraph`, `Papers.arxiv_2607_22542.triangleInstance`,
  `Papers.arxiv_2607_22542.triangleTour`,
  `Papers.arxiv_2607_22542.triangleInstance_shortestDist_zero_two`.
- **Five-vertex six-edge witness (`Fin 5`)**:
  `Papers.arxiv_2607_22542.fiveVertexGraph`, `Papers.arxiv_2607_22542.fiveVertexInstance`,
  `Papers.arxiv_2607_22542.fiveVertexTour`, `Papers.arxiv_2607_22542.fiveVertexSegmentedTour`.

## Source correspondence

Anchored to `main.tex`:
- Section 2.1: `pathThreeInstance`, `triangleInstance`.
- Section 3: `fiveVertexGraph`,
  `fiveVertexInstance`, `fiveVertexTour`, `fiveVertexSegmentedTour`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for compiled source discrepancies in
Sections 2.2–2.3.
-/

public section

namespace Papers.arxiv_2607_22542

section ConcreteInstances

/-- The 3-vertex path graph `0 - 1 - 2` on `Fin 3`. -/
@[expose]
def pathThreeGraph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨by omega⟩
  loopless := ⟨by omega⟩

@[simp, grind =]
lemma pathThreeGraph_adj (u v : Fin 3) :
    pathThreeGraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := Iff.rfl

instance instDecidableRelPathThreeGraphAdj : DecidableRel pathThreeGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable
    ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)))

private lemma pathThreeGraph_reachable_zero : ∀ v : Fin 3, pathThreeGraph.Reachable 0 v
  | 0 => SimpleGraph.Reachable.rfl
  | 1 => SimpleGraph.Adj.reachable (by simp)
  | 2 =>
    (SimpleGraph.Adj.reachable (show pathThreeGraph.Adj 0 1 by simp)).trans
      (SimpleGraph.Adj.reachable (show pathThreeGraph.Adj 1 2 by simp))

/-- `pathThreeGraph` is connected. -/
theorem pathThreeGraph_connected : pathThreeGraph.Connected :=
  SimpleGraph.Connected.mk fun u v ↦
    (pathThreeGraph_reachable_zero u).symm.trans (pathThreeGraph_reachable_zero v)

/-- `pathThreeGraph` has exactly `2` edges. -/
theorem pathThreeGraph_edgeFinset_card : pathThreeGraph.edgeFinset.card = 2 := by decide

/-- Edge length function for `pathThreeInstance`. -/
@[expose]
noncomputable def pathThreeLen (e : Sym2 (Fin 3)) : ℝ :=
  if e = s(0, 1) then 3 else if e = s(1, 2) then 5 else 0

/-- Edge demand function for `pathThreeInstance`. -/
@[expose]
noncomputable def pathThreeDemand (e : Sym2 (Fin 3)) : ℝ :=
  if e = s(0, 1) then 2 else if e = s(1, 2) then 4 else 0

lemma pathThreeDemand_def (e : Sym2 (Fin 3)) :
    pathThreeDemand e = if e = s(0, 1) then 2 else if e = s(1, 2) then 4 else 0 := rfl

/-- Concrete CPP-LC instance on `pathThreeGraph` with depot `0`, curb weight `1`, edge `s(0, 1)`
of length `3` and demand `2`, and edge `s(1, 2)` of length `5` and demand `4`. -/
@[expose]
noncomputable def pathThreeInstance : CppLcInstance pathThreeGraph where
  depot := 0; len := pathThreeLen; demand := pathThreeDemand; curbWeight := 1
  len_nonneg _ _ := by rw [pathThreeLen]; split_ifs <;> norm_num
  demand_nonneg _ _ := by rw [pathThreeDemand]; split_ifs <;> norm_num
  curbWeight_nonneg := by norm_num

/-- Total demand of `pathThreeInstance` equals `6`. -/
theorem pathThreeInstance_totalDemand : pathThreeInstance.totalDemand = 6 := by
  rw [CppLcInstance.totalDemand_def]
  have hset : pathThreeGraph.edgeFinset = {s(0, 1), s(1, 2)} := by decide
  rw [hset, Finset.sum_pair (by decide)]
  change pathThreeDemand s(0, 1) + pathThreeDemand s(1, 2) = 6
  simp only [pathThreeDemand, show s((1 : Fin 3), 2) ≠ s(0, 1) by decide, ↓reduceIte]; norm_num

/-- Covering closed walk `0 → 1 → 2 → 1 → 0` on `pathThreeGraph`. -/
def pathThreeTour : pathThreeGraph.Walk 0 0 :=
  .cons (by simp : pathThreeGraph.Adj 0 1) (.cons (by simp : pathThreeGraph.Adj 1 2)
    (.cons (by simp : pathThreeGraph.Adj 2 1) (.cons (by simp : pathThreeGraph.Adj 1 0) .nil)))

/-- `pathThreeTour` is a covering tour of `pathThreeGraph`. -/
theorem isCoveringTour_pathThreeTour : IsCoveringTour pathThreeGraph 0 pathThreeTour := by
  intro e he
  have he' : e ∈ pathThreeGraph.edgeFinset := SimpleGraph.mem_edgeFinset.mpr he
  have hset : pathThreeGraph.edgeFinset = {s(0, 1), s(1, 2)} := by decide
  rw [hset, Finset.mem_insert, Finset.mem_singleton] at he'
  rcases he' with rfl | rfl <;> simp [pathThreeTour, Sym2.eq_swap]

/-- Exact traversal cost of `pathThreeTour` on `pathThreeInstance` is `41`. -/
theorem pathThreeInstance_walkCost_pathThreeTour :
    pathThreeInstance.walkCost pathThreeTour = 41 := by
  rw [CppLcInstance.walkCost_def, CppLcInstance.walkTraversal_def, pathThreeInstance_totalDemand]
  simp only [pathThreeTour, SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_nil]
  rw [walkTraversalAux_cons_notMem _ _ _ _ (by decide),
    walkTraversalAux_cons_notMem _ _ _ _ (by decide),
    walkTraversalAux_cons_mem _ _ _ _ (by decide),
    walkTraversalAux_cons_mem _ _ _ _ (by decide), walkTraversalAux_nil]
  simp only [CppLcInstance.serviceCost_def, CppLcInstance.deadheadCost_def,
    SimpleGraph.Dart.edge_mk]
  change 0 + pathThreeLen s(0, 1) * (1 + 6 - pathThreeDemand s(0, 1) / 2) +
    pathThreeLen s(1, 2) * (1 + (6 - pathThreeDemand s(0, 1)) - pathThreeDemand s(1, 2) / 2) +
    pathThreeLen s(2, 1) * (1 + (6 - pathThreeDemand s(0, 1) - pathThreeDemand s(1, 2))) +
    pathThreeLen s(1, 0) * (1 + (6 - pathThreeDemand s(0, 1) - pathThreeDemand s(1, 2))) = 41
  rw [show s((2 : Fin 3), 1) = s(1, 2) from Sym2.eq_swap,
    show s((1 : Fin 3), 0) = s(0, 1) from Sym2.eq_swap]
  simp only [pathThreeLen, pathThreeDemand, show s((1 : Fin 3), 2) ≠ s(0, 1) by decide,
    ↓reduceIte]; norm_num

/-- Complete triangle graph `K₃` on `Fin 3`. -/
@[expose]
def triangleGraph : SimpleGraph (Fin 3) := ⊤

lemma triangleGraph_def : triangleGraph = (⊤ : SimpleGraph (Fin 3)) := rfl

instance instDecidableRelTriangleGraphAdj : DecidableRel triangleGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((⊤ : SimpleGraph (Fin 3)).Adj u v))

/-- `triangleGraph` is connected. -/
theorem triangleGraph_connected : triangleGraph.Connected :=
  SimpleGraph.Connected.mk fun _ _ ↦ SimpleGraph.reachable_top

/-- Edge length function for `triangleInstance`. -/
@[expose]
noncomputable def triangleLen (e : Sym2 (Fin 3)) : ℝ :=
  if e = s(0, 1) then 2 else if e = s(1, 2) then 3 else if e = s(0, 2) then 10 else 0

/-- Edge demand function for `triangleInstance`. -/
@[expose]
noncomputable def triangleDemand (e : Sym2 (Fin 3)) : ℝ :=
  if e = s(0, 1) then 3 else if e = s(1, 2) then 1 else if e = s(0, 2) then 2 else 0

/-- Concrete non-uniform CPP-LC instance on `triangleGraph` where the shortest path `0 - 1 - 2`
of length `5` is strictly shorter than the direct edge length `10` on `s(0, 2)`. -/
@[expose]
noncomputable def triangleInstance : CppLcInstance triangleGraph where
  depot := 0; len := triangleLen; demand := triangleDemand; curbWeight := 1
  len_nonneg _ _ := by rw [triangleLen]; split_ifs <;> norm_num
  demand_nonneg _ _ := by rw [triangleDemand]; split_ifs <;> norm_num
  curbWeight_nonneg := by norm_num

/-- Covering Eulerian closed walk `0 → 1 → 2 → 0` on `triangleGraph`. -/
def triangleTour : triangleGraph.Walk 0 0 :=
  SimpleGraph.Walk.cons (by decide : triangleGraph.Adj 0 1)
    (SimpleGraph.Walk.cons (by decide : triangleGraph.Adj 1 2)
      (SimpleGraph.Walk.cons (by decide : triangleGraph.Adj 2 0) SimpleGraph.Walk.nil))

/-- `triangleTour` is a covering tour of `triangleGraph`. -/
theorem isCoveringTour_triangleTour : IsCoveringTour triangleGraph 0 triangleTour := by
  intro e he
  have he' : e ∈ triangleGraph.edgeFinset := SimpleGraph.mem_edgeFinset.mpr he
  have hset : triangleGraph.edgeFinset = {s(0, 1), s(1, 2), s(0, 2)} := by decide
  rw [hset, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he'
  rcases he' with rfl | rfl | rfl <;> simp [triangleTour, Sym2.eq_swap]

/-- Exact shortest-path distance `shortestDist 0 2 = 5` on `triangleInstance`, strictly smaller
than `triangleInstance.adjLen 0 2 = 10`. -/
theorem triangleInstance_shortestDist_zero_two : triangleInstance.shortestDist 0 2 = 5 := by
  have h01 : triangleInstance.adjLen 0 1 = 2 := by
    rw [triangleInstance.adjLen_of_adj (by decide : triangleGraph.Adj 0 1)]
    change triangleLen s(0, 1) = 2; simp [triangleLen]
  have h12 : triangleInstance.adjLen 1 2 = 3 := by
    rw [triangleInstance.adjLen_of_adj (by decide : triangleGraph.Adj 1 2)]
    change triangleLen s(1, 2) = 3
    simp [triangleLen, show s((1 : Fin 3), 2) ≠ s(0, 1) by decide]
  have h02 : triangleInstance.adjLen 0 2 = 10 := by
    rw [triangleInstance.adjLen_of_adj (by decide : triangleGraph.Adj 0 2)]
    change triangleLen s(0, 2) = 10
    simp [triangleLen, show s((0 : Fin 3), 2) ≠ s(0, 1) by decide,
      show s((0 : Fin 3), 2) ≠ s(1, 2) by decide]
  let p : triangleGraph.Walk 0 2 :=
    SimpleGraph.Walk.cons (by decide : triangleGraph.Adj 0 1)
      (SimpleGraph.Walk.cons (by decide : triangleGraph.Adj 1 2) SimpleGraph.Walk.nil)
  have hp_wt : p.weight triangleInstance.adjLen = 5 := by
    rw [SimpleGraph.Walk.weight_cons, SimpleGraph.Walk.weight_cons, SimpleGraph.Walk.weight_nil,
      h01, h12]; norm_num
  refine le_antisymm ((triangleInstance.shortestDist_le_walk_weight p).trans_eq hp_wt) ?_
  rw [CppLcInstance.shortestDist_def, SimpleGraph.weightedDist_def]
  refine le_csInf ⟨5, p, hp_wt⟩ ?_
  rintro _ ⟨q, rfl⟩
  refine le_trans ?_ (q.weight_bypass_le fun _ _ _ ↦ triangleInstance.adjLen_nonneg _ _)
  have hlen : q.bypass.length < 3 := by simpa using q.bypass_isPath.length_lt
  cases hqb : q.bypass with
  | @cons _ b _ hab q' =>
    cases q' with
    | nil => rw [SimpleGraph.Walk.weight_cons, SimpleGraph.Walk.weight_nil, h02]; norm_num
    | @cons _ c _ hbc q'' =>
      cases q'' with
      | nil =>
        have hb : b = 1 := by have := hab.ne.symm; have := hbc.ne; omega
        subst hb
        rw [SimpleGraph.Walk.weight_cons, SimpleGraph.Walk.weight_cons,
          SimpleGraph.Walk.weight_nil, h01, h12]; norm_num
      | cons _ _ => simp only [hqb, SimpleGraph.Walk.length_cons] at hlen; omega

/-- Edge set of the 5-vertex, 6-edge graph (`{0,1}, {0,4}, {2,1}, {1,3}, {4,3}, {2,3}` in
0-indexed coordinates). -/
@[expose]
def fiveVertexEdges : Finset (Sym2 (Fin 5)) :=
  {s(0, 1), s(0, 4), s(1, 2), s(1, 3), s(3, 4), s(2, 3)}

/-- The 5-vertex, 6-edge undirected graph on `Fin 5` matching `{0,1}, {0,4}, {2,1}, {1,3},
{4,3}, {2,3}`. -/
@[expose]
def fiveVertexGraph : SimpleGraph (Fin 5) where
  Adj u v := s(u, v) ∈ fiveVertexEdges
  symm := ⟨fun u v h ↦ by simpa [Sym2.eq_swap] using h⟩
  loopless := ⟨fun u ↦ by revert u; decide⟩

@[simp, grind =]
lemma fiveVertexGraph_adj (u v : Fin 5) :
    fiveVertexGraph.Adj u v ↔ s(u, v) ∈ fiveVertexEdges := Iff.rfl

instance instDecidableRelFiveVertexGraphAdj : DecidableRel fiveVertexGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (s(u, v) ∈ fiveVertexEdges))

private lemma fiveVertexGraph_reachable_zero : ∀ v : Fin 5, fiveVertexGraph.Reachable 0 v
  | 0 => SimpleGraph.Reachable.rfl
  | 1 => SimpleGraph.Adj.reachable (by decide)
  | 2 => (SimpleGraph.Adj.reachable (show fiveVertexGraph.Adj 0 1 by decide)).trans
      (SimpleGraph.Adj.reachable (show fiveVertexGraph.Adj 1 2 by decide))
  | 3 => (SimpleGraph.Adj.reachable (show fiveVertexGraph.Adj 0 1 by decide)).trans
      (SimpleGraph.Adj.reachable (show fiveVertexGraph.Adj 1 3 by decide))
  | 4 => SimpleGraph.Adj.reachable (by decide)

/-- `fiveVertexGraph` is connected. -/
theorem fiveVertexGraph_connected : fiveVertexGraph.Connected :=
  SimpleGraph.Connected.mk fun u v ↦
    (fiveVertexGraph_reachable_zero u).symm.trans (fiveVertexGraph_reachable_zero v)

/-- `fiveVertexGraph.edgeFinset` equals `fiveVertexEdges`. -/
theorem fiveVertexGraph_edgeFinset_eq : fiveVertexGraph.edgeFinset = fiveVertexEdges := by decide

/-- `fiveVertexGraph` has `6` edges. -/
theorem fiveVertexGraph_edgeFinset_card : fiveVertexGraph.edgeFinset.card = 6 := by decide

/-- Edge length function for `fiveVertexInstance`. -/
@[expose]
noncomputable def fiveVertexLen (e : Sym2 (Fin 5)) : ℝ :=
  if e = s(0, 1) then 2 else if e = s(0, 4) then 3 else if e = s(1, 2) then 4
  else if e = s(1, 3) then 5 else if e = s(2, 3) then 1 else if e = s(3, 4) then 3 else 0

/-- Edge demand function for `fiveVertexInstance`. -/
@[expose]
noncomputable def fiveVertexDemand (e : Sym2 (Fin 5)) : ℝ :=
  if e = s(0, 1) then 4 else if e = s(0, 4) then 2 else if e = s(1, 2) then 6
  else if e = s(1, 3) then 2 else if e = s(2, 3) then 4 else if e = s(3, 4) then 2 else 0

/-- Concrete non-degenerate CPP-LC instance on `fiveVertexGraph` with depot `0` and curb weight
`1`. -/
@[expose]
noncomputable def fiveVertexInstance : CppLcInstance fiveVertexGraph where
  depot := 0; len := fiveVertexLen; demand := fiveVertexDemand; curbWeight := 1
  len_nonneg _ _ := by rw [fiveVertexLen]; split_ifs <;> norm_num
  demand_nonneg _ _ := by rw [fiveVertexDemand]; split_ifs <;> norm_num
  curbWeight_nonneg := by norm_num

/-- Total demand of `fiveVertexInstance` equals `20`. -/
theorem fiveVertexInstance_totalDemand : fiveVertexInstance.totalDemand = 20 := by
  rw [CppLcInstance.totalDemand_def, fiveVertexGraph_edgeFinset_eq]
  change ∑ e ∈ ({s(0, 1), s(0, 4), s(1, 2), s(1, 3), s(3, 4), s(2, 3)} : Finset (Sym2 (Fin 5))),
    fiveVertexDemand e = 20
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [fiveVertexDemand]; norm_num

/-- Covering closed walk `0 → 1 → 3 → 2 → 1 → 0 → 4 → 3 → 1 → 0` on `fiveVertexGraph`. -/
def fiveVertexTour : fiveVertexGraph.Walk 0 0 :=
  .cons (by decide : fiveVertexGraph.Adj 0 1) (.cons (by decide : fiveVertexGraph.Adj 1 3)
    (.cons (by decide : fiveVertexGraph.Adj 3 2) (.cons (by decide : fiveVertexGraph.Adj 2 1)
      (.cons (by decide : fiveVertexGraph.Adj 1 0) (.cons (by decide : fiveVertexGraph.Adj 0 4)
        (.cons (by decide : fiveVertexGraph.Adj 4 3) (.cons (by decide : fiveVertexGraph.Adj 3 1)
          (.cons (by decide : fiveVertexGraph.Adj 1 0) .nil))))))))

/-- `fiveVertexTour` is a covering tour of `fiveVertexGraph`. -/
theorem isCoveringTour_fiveVertexTour : IsCoveringTour fiveVertexGraph 0 fiveVertexTour := by
  intro e he
  have he' : e ∈ fiveVertexEdges :=
    fiveVertexGraph_edgeFinset_eq ▸ SimpleGraph.mem_edgeFinset.mpr he
  simp only [fiveVertexEdges, Finset.mem_insert, Finset.mem_singleton] at he'
  rcases he' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [fiveVertexTour, Sym2.eq_swap]

/-- Exact traversal cost of `fiveVertexTour` on `fiveVertexInstance` is `198`, exercising both
edge service and load-dependent deadheading. -/
theorem fiveVertexInstance_walkCost_fiveVertexTour :
    fiveVertexInstance.walkCost fiveVertexTour = 198 := by
  rw [CppLcInstance.walkCost_def, CppLcInstance.walkTraversal_def, fiveVertexInstance_totalDemand]
  simp only [fiveVertexTour, SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_nil]
  rw [walkTraversalAux_cons_notMem _ _ _ _ (by decide),
    walkTraversalAux_cons_notMem _ _ _ _ (by decide),
    walkTraversalAux_cons_notMem _ _ _ _ (by decide),
    walkTraversalAux_cons_notMem _ _ _ _ (by decide),
    walkTraversalAux_cons_mem _ _ _ _ (by decide),
    walkTraversalAux_cons_notMem _ _ _ _ (by decide),
    walkTraversalAux_cons_notMem _ _ _ _ (by decide),
    walkTraversalAux_cons_mem _ _ _ _ (by decide),
    walkTraversalAux_cons_mem _ _ _ _ (by decide), walkTraversalAux_nil]
  simp only [CppLcInstance.serviceCost_def, CppLcInstance.deadheadCost_def,
    SimpleGraph.Dart.edge_mk]
  have hc : fiveVertexInstance.curbWeight = 1 := rfl
  have hl : ∀ e, fiveVertexInstance.len e = fiveVertexLen e := fun _ ↦ rfl
  have hd : ∀ e, fiveVertexInstance.demand e = fiveVertexDemand e := fun _ ↦ rfl
  rw [hc]
  simp only [hl, hd, show s((3 : Fin 5), 2) = s(2, 3) from Sym2.eq_swap,
    show s((2 : Fin 5), 1) = s(1, 2) from Sym2.eq_swap,
    show s((1 : Fin 5), 0) = s(0, 1) from Sym2.eq_swap,
    show s((4 : Fin 5), 3) = s(3, 4) from Sym2.eq_swap,
    show s((3 : Fin 5), 1) = s(1, 3) from Sym2.eq_swap]
  simp only [fiveVertexLen, fiveVertexDemand, Sym2.eq_iff, Fin.reduceEq,
    and_self, or_self, ↓reduceIte, false_and, and_false]; norm_num

/-- Service dart sequence for `fiveVertexSegmentedTour`. -/
def fiveVertexServiceDart : Fin 6 → fiveVertexGraph.Dart
  | 0 => ⟨(0, 1), by decide⟩ | 1 => ⟨(1, 3), by decide⟩ | 2 => ⟨(3, 2), by decide⟩
  | 3 => ⟨(2, 1), by decide⟩ | 4 => ⟨(0, 4), by decide⟩ | 5 => ⟨(4, 3), by decide⟩

/-- Deadheading walk for segment `k` of `fiveVertexSegmentedTour`. -/
def fiveVertexDeadhead : ∀ k : Fin 6,
    fiveVertexGraph.Walk (fiveVertexServiceDart k).snd
      (if h : k.val + 1 < 6 then (fiveVertexServiceDart ⟨k.val + 1, h⟩).fst else 0)
  | 0 | 1 | 2 | 4 => SimpleGraph.Walk.nil
  | 3 => SimpleGraph.Walk.cons (by decide : fiveVertexGraph.Adj 1 0) SimpleGraph.Walk.nil
  | 5 => SimpleGraph.Walk.cons (by decide : fiveVertexGraph.Adj 3 1)
      (SimpleGraph.Walk.cons (by decide : fiveVertexGraph.Adj 1 0) SimpleGraph.Walk.nil)

/-- Explicit `SegmentedTour` witness corresponding to `fiveVertexTour` on `fiveVertexInstance`,
demonstrating non-vacuity of `SegmentedTour` on a 5-vertex, 6-edge graph. -/
noncomputable def fiveVertexSegmentedTour :
    SegmentedTour fiveVertexInstance (by rw [fiveVertexGraph_edgeFinset_card]; omega) where
  serviceDart k := fiveVertexServiceDart (k.cast fiveVertexGraph_edgeFinset_card)
  edge_injective := by
    intro a b hab
    have hinj : ∀ x y : Fin 6,
        (fiveVertexServiceDart x).edge = (fiveVertexServiceDart y).edge → x = y := by decide
    exact Fin.cast_injective fiveVertexGraph_edgeFinset_card (hinj _ _ hab)
  fst_zero := rfl
  deadheadWalk k :=
    (fiveVertexDeadhead (k.cast fiveVertexGraph_edgeFinset_card)).copy rfl (by
      by_cases h : k.val + 1 < 6
      · have h' : k.val + 1 < fiveVertexGraph.edgeFinset.card := by
          have h6 := fiveVertexGraph_edgeFinset_card; omega
        simp [h, h']
      · have h' : ¬k.val + 1 < fiveVertexGraph.edgeFinset.card := by
          have h6 := fiveVertexGraph_edgeFinset_card; omega
        simp [h, h']; rfl)
  deadhead_mem_prefix k e he := by
    rw [SimpleGraph.Walk.edges_copy] at he
    rcases k with ⟨_ | _ | _ | _ | _ | _ | k, hk⟩ <;>
      first
      | (change e ∈ [] at he; cases he)
      | (change e ∈ [s(1, 0)] at he; rw [List.mem_singleton] at he
         refine ⟨⟨0, by omega⟩, by simp [Fin.le_def], ?_⟩
         rw [he]; simp [fiveVertexServiceDart, Sym2.eq_swap])
      | (change e ∈ [s(3, 1), s(1, 0)] at he; rw [List.mem_cons, List.mem_singleton] at he
         rcases he with rfl | rfl
         · refine ⟨⟨1, by omega⟩, by simp [Fin.le_def], ?_⟩
           simp [fiveVertexServiceDart, Sym2.eq_swap]
         · refine ⟨⟨0, by omega⟩, by simp [Fin.le_def], ?_⟩
           simp [fiveVertexServiceDart, Sym2.eq_swap])
      | (have hk6 : k + 6 < 6 := fiveVertexGraph_edgeFinset_card ▸ hk; omega)

end ConcreteInstances

attribute [nolint defsWithUnderscore]
  pathThreeGraph instDecidableRelPathThreeGraphAdj pathThreeLen pathThreeDemand
  pathThreeInstance pathThreeTour triangleGraph instDecidableRelTriangleGraphAdj
  triangleLen triangleDemand triangleInstance triangleTour fiveVertexEdges
  fiveVertexGraph instDecidableRelFiveVertexGraphAdj fiveVertexLen fiveVertexDemand
  fiveVertexInstance fiveVertexTour fiveVertexServiceDart fiveVertexDeadhead
  fiveVertexSegmentedTour

end Papers.arxiv_2607_22542
