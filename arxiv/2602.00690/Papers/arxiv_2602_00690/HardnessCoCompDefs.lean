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

public import CslibFrontier.Computability.Complexity.Problems.IndependentSet
public import Papers.arxiv_2602_00690.HardnessCoCompNP

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime

/-!
# Diamond-Chain Reduction Definitions for Co-comparability and AT-Free Graphs

This helper module defines the polynomial-time diamond-chain reduction from
`Cslib.Complexity.IndependentSet` to **Miniature Painting** on co-comparability (and hence AT-free)
graphs, proves its polynomial-time computability, and establishes its exact adjacency structure and
co-comparability property.

## Main definitions

* `coCompEdges`, `coCompActive`, `buildCoCompPainting`, `indepSetToCoCompPainting`: the
  diamond-chain reduction from `IndependentSetInstance` to `PaintingDecisionInstance`.
* `diamondLayer`: the layer index of each diamond-chain vertex, inducing a transitive orientation of
  the complement graph.

## Main results

* `computableInPolyTime_indepSetToCoCompPainting`: the reduction runs in polynomial time.
* `buildCoCompPainting_isCoComparability`, `indepSetToCoCompPainting_isCoComparability`: the
  produced graphs are co-comparability graphs.
-/

public section

namespace Papers.arxiv_2602_00690

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM

/-- Undirected edge list `(i, j)` with `i < j < |V|` and `H.adjBool V[i] V[j] = true`. -/
def coCompEdges (H : Graph) : List (ℕ × ℕ) :=
  let V := H.distinctVertices
  let n := V.length
  (List.range n).flatMap fun i ↦
    ((List.range n).filter fun j ↦ decide (i < j) && H.adjBool (V.getD i 0) (V.getD j 0)).map
      fun j ↦ (i, j)

/-- Indices `i < |V|` of non-isolated vertices of `H`. -/
def coCompActive (H : Graph) : List ℕ :=
  let V := H.distinctVertices
  let n := V.length
  (List.range n).filter fun i ↦
    (List.range n).any fun j ↦ H.adjBool (V.getD i 0) (V.getD j 0)

/-- Trivial YES co-comparability instance (`K_1`, budget `1`). -/
@[expose] def trivialYesCoComp : PaintingDecisionInstance :=
  ⟨⟨⟨[0], []⟩, [0]⟩, 1⟩

/-- Trivial NO co-comparability instance (`K_1`, budget `0`). -/
@[expose] def trivialNoCoComp : PaintingDecisionInstance :=
  ⟨⟨⟨[0], []⟩, [0]⟩, 0⟩

/-- Main diamond-chain construction for `IndependentSetInstance`. -/
@[expose] def buildCoCompPainting (x : IndependentSetInstance) : PaintingDecisionInstance :=
  let n := x.graph.distinctVertices.length
  let edges := coCompEdges x.graph
  let m := edges.length
  let verts := List.range (4 * m)
  let intraE : List (ℕ × ℕ) := (List.range m).flatMap fun j ↦
    [(4 * j, 4 * j + 1), (4 * j, 4 * j + 2), (4 * j + 1, 4 * j + 2),
     (4 * j + 1, 4 * j + 3), (4 * j + 2, 4 * j + 3)]
  let interE : List (ℕ × ℕ) := (List.range (m - 1)).map fun j ↦ (4 * j + 3, 4 * (j + 1))
  let cols : List ℕ := edges.zipIdx.flatMap fun p ↦
    [2 * p.2 + 1, 2 * p.1.1, 2 * p.1.2, 2 * p.2 + 1]
  ⟨⟨⟨verts, intraE ++ interE⟩, cols⟩, n + 2 * m - x.m⟩

/-- Polynomial-time reduction from `IndependentSet` to co-comparability Miniature Painting. -/
@[expose] def indepSetToCoCompPainting (x : IndependentSetInstance) : PaintingDecisionInstance :=
  let n := x.graph.distinctVertices.length
  let nAct := (coCompActive x.graph).length
  if decide (x.m ≤ n - nAct) then trivialYesCoComp
  else if decide (n < x.m) then trivialNoCoComp
  else buildCoCompPainting x

private theorem computableInPolyTime_coCompEdges :
    ComputableInPolyTime (fun x : IndependentSetInstance ↦ coCompEdges x.graph)
      encIndependentSetInstance (encList (encPair encUnary encUnary)) := by
  unfold coCompEdges
  have hG := encIndependentSetInstance_graph_polyTime ComputableInPolyTime.id'
  have hV : ComputableInPolyTime (fun x : IndependentSetInstance ↦ x.graph.distinctVertices)
      encIndependentSetInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hG
  have hn : ComputableInPolyTime (fun x : IndependentSetInstance ↦ x.graph.distinctVertices.length)
      encIndependentSetInstance encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hV
  have hr : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦ List.range x.graph.distinctVertices.length)
      encIndependentSetInstance (encList encUnary) :=
    ComputableInPolyTime.range.comp hn
  refine ComputableInPolyTime.flatMapWithInput hr ?_
  set e1 := encPair encIndependentSetInstance encUnary
  have hr1 : ComputableInPolyTime
      (fun p : IndependentSetInstance × ℕ ↦ List.range p.1.graph.distinctVertices.length)
      e1 (encList encUnary) :=
    hr.comp (ComputableInPolyTime.fst encIndependentSetInstance encUnary)
  have hfilt : ComputableInPolyTime
      (fun p : IndependentSetInstance × ℕ ↦
        (List.range p.1.graph.distinctVertices.length).filter fun j ↦
          decide (p.2 < j) &&
            p.1.graph.adjBool (p.1.graph.distinctVertices.getD p.2 0)
              (p.1.graph.distinctVertices.getD j 0))
      e1 (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput hr1 ?_
    set e2 := encPair e1 encUnary
    have hp1 : ComputableInPolyTime (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.1)
        e2 encIndependentSetInstance :=
      (ComputableInPolyTime.fst encIndependentSetInstance encUnary).comp
        (ComputableInPolyTime.fst e1 encUnary)
    have hG2 := hG.comp hp1
    have hV2 := hV.comp hp1
    have hi2 : ComputableInPolyTime (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.2)
        e2 encUnary :=
      (ComputableInPolyTime.snd encIndependentSetInstance encUnary).comp
        (ComputableInPolyTime.fst e1 encUnary)
    have hj2 : ComputableInPolyTime (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.2)
        e2 encUnary :=
      ComputableInPolyTime.snd e1 encUnary
    have hlt := ComputableInPolyTime.unary_lt' hi2 hj2
    have hu2 : ComputableInPolyTime
        (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.1.graph.distinctVertices.getD q.1.2 0)
        e2 encNat :=
      (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
        (hV2.prod hi2)
    have hv2 : ComputableInPolyTime
        (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.1.graph.distinctVertices.getD q.2 0)
        e2 encNat :=
      (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
        (hV2.prod hj2)
    have hadj := Graph.computableInPolyTime_adjBool_comp hG2 hu2 hv2
    exact ComputableInPolyTime.bool_and.comp (hlt.prod hadj)
  refine ComputableInPolyTime.mapWithInput hfilt ?_
  have hi2 : ComputableInPolyTime (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.2)
      (encPair e1 encUnary) encUnary :=
    (ComputableInPolyTime.snd encIndependentSetInstance encUnary).comp
      (ComputableInPolyTime.fst e1 encUnary)
  have hj2 : ComputableInPolyTime (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.2)
      (encPair e1 encUnary) encUnary :=
    ComputableInPolyTime.snd e1 encUnary
  exact ComputableInPolyTime.pair (enc := encPair encUnary encUnary) hi2 hj2

private theorem computableInPolyTime_coCompActive :
    ComputableInPolyTime (fun x : IndependentSetInstance ↦ coCompActive x.graph)
      encIndependentSetInstance (encList encUnary) := by
  unfold coCompActive
  have hG := encIndependentSetInstance_graph_polyTime ComputableInPolyTime.id'
  have hV : ComputableInPolyTime (fun x : IndependentSetInstance ↦ x.graph.distinctVertices)
      encIndependentSetInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hG
  have hn : ComputableInPolyTime (fun x : IndependentSetInstance ↦ x.graph.distinctVertices.length)
      encIndependentSetInstance encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hV
  have hr : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦ List.range x.graph.distinctVertices.length)
      encIndependentSetInstance (encList encUnary) :=
    ComputableInPolyTime.range.comp hn
  refine ComputableInPolyTime.filterWithInput hr ?_
  set e1 := encPair encIndependentSetInstance encUnary
  have hr1 : ComputableInPolyTime
      (fun p : IndependentSetInstance × ℕ ↦ List.range p.1.graph.distinctVertices.length)
      e1 (encList encUnary) :=
    hr.comp (ComputableInPolyTime.fst encIndependentSetInstance encUnary)
  refine ComputableInPolyTime.anyWithInput hr1 ?_
  set e2 := encPair e1 encUnary
  have hp1 : ComputableInPolyTime (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.1)
      e2 encIndependentSetInstance :=
    (ComputableInPolyTime.fst encIndependentSetInstance encUnary).comp
      (ComputableInPolyTime.fst e1 encUnary)
  have hG2 := hG.comp hp1
  have hV2 := hV.comp hp1
  have hi2 : ComputableInPolyTime (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.2)
      e2 encUnary :=
    (ComputableInPolyTime.snd encIndependentSetInstance encUnary).comp
      (ComputableInPolyTime.fst e1 encUnary)
  have hj2 : ComputableInPolyTime (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.2)
      e2 encUnary :=
    ComputableInPolyTime.snd e1 encUnary
  have hu2 : ComputableInPolyTime
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.1.graph.distinctVertices.getD q.1.2 0)
      e2 encNat :=
    (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
      (hV2.prod hi2)
  have hv2 : ComputableInPolyTime
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.1.graph.distinctVertices.getD q.2 0)
      e2 encNat :=
    (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
      (hV2.prod hj2)
  exact Graph.computableInPolyTime_adjBool_comp hG2 hu2 hv2

private theorem computableInPolyTime_buildCoCompPainting :
    ComputableInPolyTime buildCoCompPainting
      encIndependentSetInstance encPaintingDecisionInstance := by
  unfold buildCoCompPainting
  have hG := encIndependentSetInstance_graph_polyTime ComputableInPolyTime.id'
  have hxm := encIndependentSetInstance_m_polyTime ComputableInPolyTime.id'
  have hn : ComputableInPolyTime (fun x : IndependentSetInstance ↦ x.graph.distinctVertices.length)
      encIndependentSetInstance encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hedges := computableInPolyTime_coCompEdges
  have hm : ComputableInPolyTime (fun x : IndependentSetInstance ↦ (coCompEdges x.graph).length)
      encIndependentSetInstance encUnary :=
    (ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp hedges
  have h4m : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦ 4 * (coCompEdges x.graph).length)
      encIndependentSetInstance encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hm
  have hverts : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦ List.range (4 * (coCompEdges x.graph).length))
      encIndependentSetInstance (encList encNat) := by
    have hmap : ComputableInPolyTime
        (fun x : IndependentSetInstance ↦
          (List.range (4 * (coCompEdges x.graph).length)).map fun i ↦ i)
        encIndependentSetInstance (encList encNat) :=
      ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp h4m)
        (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.snd encIndependentSetInstance encUnary))
    simpa [List.map_id'] using hmap
  have hrm : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦ List.range (coCompEdges x.graph).length)
      encIndependentSetInstance (encList encUnary) :=
    ComputableInPolyTime.range.comp hm
  have hintra : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦
        (List.range (coCompEdges x.graph).length).flatMap fun j ↦
          [(4 * j, 4 * j + 1), (4 * j, 4 * j + 2), (4 * j + 1, 4 * j + 2),
           (4 * j + 1, 4 * j + 3), (4 * j + 2, 4 * j + 3)])
      encIndependentSetInstance (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrm ?_
    set e1 := encPair encIndependentSetInstance encUnary
    have hj : ComputableInPolyTime (fun p : IndependentSetInstance × ℕ ↦ p.2) e1 encUnary :=
      ComputableInPolyTime.snd _ _
    have h4j := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hj)
    have h4j1 := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hj)
        (ComputableInPolyTime.const 1))
    have h4j2 := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hj)
        (ComputableInPolyTime.const 2))
    have h4j3 := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hj)
        (ComputableInPolyTime.const 3))
    have p1 := ComputableInPolyTime.pair (enc := encPair encNat encNat) h4j h4j1
    have p2 := ComputableInPolyTime.pair (enc := encPair encNat encNat) h4j h4j2
    have p3 := ComputableInPolyTime.pair (enc := encPair encNat encNat) h4j1 h4j2
    have p4 := ComputableInPolyTime.pair (enc := encPair encNat encNat) h4j1 h4j3
    have p5 := ComputableInPolyTime.pair (enc := encPair encNat encNat) h4j2 h4j3
    exact ComputableInPolyTime.cons' p1 (ComputableInPolyTime.cons' p2
      (ComputableInPolyTime.cons' p3 (ComputableInPolyTime.cons' p4
        (ComputableInPolyTime.cons' p5 (ComputableInPolyTime.const [])))))
  have hinter : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦
        (List.range ((coCompEdges x.graph).length - 1)).map fun j ↦ (4 * j + 3, 4 * (j + 1)))
      encIndependentSetInstance (encList (encPair encNat encNat)) := by
    have hrm1 := ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_sub' hm (ComputableInPolyTime.const 1))
    refine ComputableInPolyTime.mapWithInput hrm1 ?_
    set e1 := encPair encIndependentSetInstance encUnary
    have hj : ComputableInPolyTime (fun p : IndependentSetInstance × ℕ ↦ p.2) e1 encUnary :=
      ComputableInPolyTime.snd _ _
    have h4j3 := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hj)
        (ComputableInPolyTime.const 3))
    have h4j4 := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4)
        (ComputableInPolyTime.unary_add' hj (ComputableInPolyTime.const 1)))
    exact ComputableInPolyTime.pair (enc := encPair encNat encNat) h4j3 h4j4
  have hgraph : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦ (buildCoCompPainting x).inst.graph)
      encIndependentSetInstance encGraph :=
    encGraph_mk_polyTime hverts (ComputableInPolyTime.listAppend' hintra hinter)
  have hzip : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦ (coCompEdges x.graph).zipIdx)
      encIndependentSetInstance (encList (encPair (encPair encUnary encUnary) encUnary)) :=
    (ComputableInPolyTime.zipIdx (encPair encUnary encUnary)).comp hedges
  have hcols : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦
        (coCompEdges x.graph).zipIdx.flatMap fun p ↦
          [2 * p.2 + 1, 2 * p.1.1, 2 * p.1.2, 2 * p.2 + 1])
      encIndependentSetInstance (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput hzip ?_
    set ep := encPair (encPair encUnary encUnary) encUnary
    set e1 := encPair encIndependentSetInstance ep
    have hp : ComputableInPolyTime
        (fun q : IndependentSetInstance × ((ℕ × ℕ) × ℕ) ↦ q.2) e1 ep :=
      ComputableInPolyTime.snd _ _
    have hp2 : ComputableInPolyTime
        (fun q : IndependentSetInstance × ((ℕ × ℕ) × ℕ) ↦ q.2.2) e1 encUnary :=
      (ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary).comp hp
    have hp1 : ComputableInPolyTime
        (fun q : IndependentSetInstance × ((ℕ × ℕ) × ℕ) ↦ q.2.1) e1 (encPair encUnary encUnary) :=
      (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).comp hp
    have hcOdd := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hp2)
        (ComputableInPolyTime.const 1))
    have hc1 := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
        ((ComputableInPolyTime.fst encUnary encUnary).comp hp1))
    have hc2 := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
        ((ComputableInPolyTime.snd encUnary encUnary).comp hp1))
    exact ComputableInPolyTime.cons' hcOdd (ComputableInPolyTime.cons' hc1
      (ComputableInPolyTime.cons' hc2
        (ComputableInPolyTime.cons' hcOdd (ComputableInPolyTime.const []))))
  have hinst := encPaintingInstance_mk_polyTime hgraph hcols
  have h2m := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hm)
  have hbound := ComputableInPolyTime.binary_sub'
    (ComputableInPolyTime.binary_add' (ComputableInPolyTime.unary_to_binary.comp hn) h2m) hxm
  exact encPaintingDecisionInstance_mk_polyTime hinst hbound

/-- The diamond-chain reduction is computable in polynomial time. -/
theorem computableInPolyTime_indepSetToCoCompPainting :
    ComputableInPolyTime indepSetToCoCompPainting
      encIndependentSetInstance encPaintingDecisionInstance := by
  unfold indepSetToCoCompPainting
  have hG := encIndependentSetInstance_graph_polyTime ComputableInPolyTime.id'
  have hxm := encIndependentSetInstance_m_polyTime ComputableInPolyTime.id'
  have hn : ComputableInPolyTime (fun x : IndependentSetInstance ↦ x.graph.distinctVertices.length)
      encIndependentSetInstance encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hnAct : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦ (coCompActive x.graph).length)
      encIndependentSetInstance encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp computableInPolyTime_coCompActive
  have hc1 := ComputableInPolyTime.binary_le' hxm
    (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_sub' hn hnAct))
  have hc2 := ComputableInPolyTime.binary_lt'
    (ComputableInPolyTime.unary_to_binary.comp hn) hxm
  exact ComputableInPolyTime.ite' hc1
    (ComputableInPolyTime.const trivialYesCoComp)
    (ComputableInPolyTime.ite' hc2
      (ComputableInPolyTime.const trivialNoCoComp)
      computableInPolyTime_buildCoCompPainting)

/-- Membership characterization for `coCompEdges`. -/
theorem mem_coCompEdges_iff (H : Graph) (p : ℕ × ℕ) :
    p ∈ coCompEdges H ↔
      ∃ (hi : p.1 < H.distinctVertices.length) (hj : p.2 < H.distinctVertices.length),
        p.1 < p.2 ∧ H.toSimpleGraph.Adj H.distinctVertices[p.1] H.distinctVertices[p.2] := by
  unfold coCompEdges
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, j, ⟨hj, hij, hadj⟩, hEq⟩
    have hp1 : i = p.1 := (Prod.mk.inj hEq).1
    have hp2 : j = p.2 := (Prod.mk.inj hEq).2
    subst hp1; subst hp2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at hadj
    simp only [Option.getD_some] at hadj
    exact ⟨hi, hj, hij, (H.adjBool_eq_true_iff _ _).mp hadj⟩
  · rintro ⟨hi, hj, hij, hadj⟩
    refine ⟨p.1, hi, p.2, ⟨hj, hij, ?_⟩, Prod.eta p⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    exact (H.adjBool_eq_true_iff _ _).mpr hadj

/-- Membership characterization for `coCompActive`. -/
theorem mem_coCompActive_iff (H : Graph) (i : ℕ) :
    i ∈ coCompActive H ↔
      ∃ (hi : i < H.distinctVertices.length) (j : ℕ) (hj : j < H.distinctVertices.length),
        H.toSimpleGraph.Adj H.distinctVertices[i] H.distinctVertices[j] := by
  unfold coCompActive
  simp only [List.mem_filter, List.mem_range, List.any_eq_true]
  constructor
  · rintro ⟨hi, j, hj, hadj⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at hadj
    simp only [Option.getD_some] at hadj
    exact ⟨hi, j, hj, (H.adjBool_eq_true_iff _ _).mp hadj⟩
  · rintro ⟨hi, j, hj, hadj⟩
    refine ⟨hi, j, hj, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    exact (H.adjBool_eq_true_iff _ _).mpr hadj

/-- `coCompActive H` has no duplicate entries. -/
theorem nodup_coCompActive (H : Graph) : (coCompActive H).Nodup :=
  List.Nodup.filter _ List.nodup_range

/-- Layer number of a vertex in the diamond chain: `3 * (v / 4) + L(v % 4)` where
`L(0) = 0`, `L(1) = L(2) = 1`, `L(3) = 2`. -/
@[expose] def diamondLayer (v : ℕ) : ℕ :=
  3 * (v / 4) + if v % 4 = 0 then 0 else if v % 4 = 1 ∨ v % 4 = 2 then 1 else 2

/-- Layer value of vertex `4 * j + r` (`r < 4`). -/
theorem diamondLayer_four_mul_add (j r : ℕ) (hr : r < 4) :
    diamondLayer (4 * j + r) =
      3 * j + if r = 0 then 0 else if r = 1 ∨ r = 2 then 1 else 2 := by
  unfold diamondLayer
  have hd : (4 * j + r) / 4 = j := by omega
  have hm : (4 * j + r) % 4 = r := by omega
  rw [hd, hm]

/-- Upper bound `diamondLayer v ≤ 3 * j` whenever `v ≤ 4 * j`. -/
theorem diamondLayer_le_three_mul {v j : ℕ} (hv : v ≤ 4 * j) : diamondLayer v ≤ 3 * j := by
  unfold diamondLayer; split_ifs <;> omega

/-- Lower bound `3 * j + 2 ≤ diamondLayer v` whenever `4 * j + 3 ≤ v`. -/
theorem three_mul_add_two_le_diamondLayer {v j : ℕ} (hv : 4 * j + 3 ≤ v) :
    3 * j + 2 ≤ diamondLayer v := by
  unfold diamondLayer; split_ifs <;> omega

/-- Two-sided layer bounds `3 * (v / 4) ≤ diamondLayer v ≤ 3 * (v / 4) + 2`. -/
theorem diamondLayer_bounds (v : ℕ) :
    3 * (v / 4) ≤ diamondLayer v ∧ diamondLayer v ≤ 3 * (v / 4) + 2 := by
  unfold diamondLayer; split_ifs <;> omega

/-- The 1-vertex graph `K_1` is a co-comparability graph. -/
theorem isCoComparability_trivial (b : ℕ) :
    IsCoComparabilityGraph
      (⟨⟨⟨[0], []⟩, [0]⟩, b⟩ : PaintingDecisionInstance).inst.graph.induced := by
  rw [isCoComparabilityGraph_iff]
  refine ⟨{
    le := fun a b ↦ a = b
    lt := fun _ _ ↦ False
    le_refl := fun _ ↦ rfl
    le_trans := fun _ _ _ h1 h2 ↦ h1.trans h2
    le_antisymm := fun _ _ h1 _ ↦ h1
    lt_iff_le_not_ge := fun a b ↦ by
      constructor
      · intro h; exact h.elim
      · rintro ⟨rfl, h⟩; exact h rfl
  }, fun u v ↦ ?_⟩
  have hu : u.1 = 0 := by simpa using u.2
  have hv : v.1 = 0 := by simpa using v.2
  have hEq : u = v := Subtype.ext (hu.trans hv.symm)
  subst hEq
  simp only [SimpleGraph.compl_adj, ne_eq, not_true_eq_false, false_and, false_iff, not_or]
  exact ⟨id, id⟩

/-- Exact adjacency characterization of the diamond chain in `buildCoCompPainting`. -/
theorem buildCoCompPainting_adj_iff (x : IndependentSetInstance)
    (u v : {w // w ∈ (buildCoCompPainting x).inst.graph.vertices}) :
    (buildCoCompPainting x).inst.graph.induced.Adj u v ↔
      u ≠ v ∧ ¬ (diamondLayer u.1 + 2 ≤ diamondLayer v.1 ∨
        diamondLayer v.1 + 2 ≤ diamondLayer u.1) := by
  set m := (coCompEdges x.graph).length
  have hu : u.1 < 4 * m := List.mem_range.mp u.2
  have hv : v.1 < 4 * m := List.mem_range.mp v.2
  rw [Graph.induced_adj]
  have hG_edges : (buildCoCompPainting x).inst.graph.edges =
      ((List.range m).flatMap fun j ↦
        [(4 * j, 4 * j + 1), (4 * j, 4 * j + 2), (4 * j + 1, 4 * j + 2),
         (4 * j + 1, 4 * j + 3), (4 * j + 2, 4 * j + 3)]) ++
      ((List.range (m - 1)).map fun j ↦ (4 * j + 3, 4 * (j + 1))) := rfl
  have hmem_edge : ∀ a b : ℕ, (a, b) ∈ (buildCoCompPainting x).inst.graph.edges ↔
      (∃ j < m, (a = 4 * j ∧ b = 4 * j + 1) ∨ (a = 4 * j ∧ b = 4 * j + 2) ∨
        (a = 4 * j + 1 ∧ b = 4 * j + 2) ∨ (a = 4 * j + 1 ∧ b = 4 * j + 3) ∨
        (a = 4 * j + 2 ∧ b = 4 * j + 3)) ∨
      (∃ j < m - 1, a = 4 * j + 3 ∧ b = 4 * (j + 1)) := by
    intro a b
    rw [hG_edges, List.mem_append, List.mem_flatMap, List.mem_map]
    simp only [List.mem_range, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩)
      · exact Or.inl ⟨j, hj, h⟩
      · exact Or.inr ⟨j, hj, h.1.symm, h.2.symm⟩
    · rintro (⟨j, hj, h⟩ | ⟨j, hj, h1, h2⟩)
      · exact Or.inl ⟨j, hj, h⟩
      · exact Or.inr ⟨j, hj, h1.symm, h2.symm⟩
  have hlayer_step : ∀ a b : ℕ, (a, b) ∈ (buildCoCompPainting x).inst.graph.edges →
      ¬ (diamondLayer a + 2 ≤ diamondLayer b ∨ diamondLayer b + 2 ≤ diamondLayer a) := by
    intro a b hab
    rcases (hmem_edge a b).mp hab with
      ⟨j, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨j, _, rfl, rfl⟩
    · rw [show 4 * j = 4 * j + 0 by omega, diamondLayer_four_mul_add j 0 (by decide),
        diamondLayer_four_mul_add j 1 (by decide)]; simp; omega
    · rw [show 4 * j = 4 * j + 0 by omega, diamondLayer_four_mul_add j 0 (by decide),
        diamondLayer_four_mul_add j 2 (by decide)]; simp; omega
    · rw [diamondLayer_four_mul_add j 1 (by decide),
        diamondLayer_four_mul_add j 2 (by decide)]; simp
    · rw [diamondLayer_four_mul_add j 1 (by decide),
        diamondLayer_four_mul_add j 3 (by decide)]; simp
    · rw [diamondLayer_four_mul_add j 2 (by decide),
        diamondLayer_four_mul_add j 3 (by decide)]; simp
    · rw [diamondLayer_four_mul_add j 3 (by decide),
        show 4 * (j + 1) = 4 * (j + 1) + 0 by omega,
        diamondLayer_four_mul_add (j + 1) 0 (by decide)]; simp; omega
  constructor
  · intro hadj
    refine ⟨fun hEq ↦ hadj.1 (congrArg Subtype.val hEq), ?_⟩
    rcases hadj.2 with h1 | h2
    · exact hlayer_step u.1 v.1 h1
    · have h := hlayer_step v.1 u.1 h2
      tauto
  · rintro ⟨hne, hlay⟩
    refine ⟨fun hEq ↦ hne (Subtype.ext hEq), ?_⟩
    have hne' : u.1 ≠ v.1 := fun hEq ↦ hne (Subtype.ext hEq)
    set ju := u.1 / 4; set ru := u.1 % 4
    set jv := v.1 / 4; set rv := v.1 % 4
    have hu_eq : u.1 = 4 * ju + ru := (Nat.div_add_mod u.1 4).symm
    have hv_eq : v.1 = 4 * jv + rv := (Nat.div_add_mod v.1 4).symm
    have hru : ru < 4 := Nat.mod_lt _ (by decide)
    have hrv : rv < 4 := Nat.mod_lt _ (by decide)
    have hju : ju < m := by omega
    have hjv : jv < m := by omega
    rw [hu_eq, hv_eq, diamondLayer_four_mul_add ju ru hru,
      diamondLayer_four_mul_add jv rv hrv] at hlay
    interval_cases ru <;> interval_cases rv <;>
      simp only [↓reduceIte, or_self, or_true, Nat.reduceEqDiff, or_false] at hlay
    all_goals
      first
        | omega
        | (have hEqj : ju = jv := by omega
           first
             | exact Or.inl ((hmem_edge u.1 v.1).mpr (Or.inl ⟨ju, hju, by omega⟩))
             | exact Or.inr ((hmem_edge v.1 u.1).mpr (Or.inl ⟨ju, hju, by omega⟩)))
        | (have hEqj : jv = ju + 1 := by omega
           exact Or.inl ((hmem_edge u.1 v.1).mpr (Or.inr ⟨ju, by omega, by omega, by omega⟩)))
        | (have hEqj : ju = jv + 1 := by omega
           exact Or.inr ((hmem_edge v.1 u.1).mpr (Or.inr ⟨jv, by omega, by omega, by omega⟩)))

/-- The diamond chain graph is a co-comparability graph. -/
theorem buildCoCompPainting_isCoComparability (x : IndependentSetInstance) :
    IsCoComparabilityGraph (buildCoCompPainting x).inst.graph.induced := by
  rw [isCoComparabilityGraph_iff]
  refine ⟨{
    le := fun a b ↦ a = b ∨ diamondLayer a.1 + 2 ≤ diamondLayer b.1
    lt := fun a b ↦ diamondLayer a.1 + 2 ≤ diamondLayer b.1
    le_refl := fun _ ↦ Or.inl rfl
    le_trans := fun a b c h1 h2 ↦ by
      rcases h1 with rfl | h1
      · exact h2
      · rcases h2 with rfl | h2
        · exact Or.inr h1
        · exact Or.inr (by omega)
    le_antisymm := fun a b h1 h2 ↦ by
      rcases h1 with rfl | h1
      · rfl
      · rcases h2 with rfl | h2
        · rfl
        · omega
    lt_iff_le_not_ge := fun a b ↦ by
      constructor
      · intro h; refine ⟨Or.inr h, ?_⟩; rintro (rfl | h2) <;> omega
      · rintro ⟨rfl | h, hnot⟩
        · exact (hnot (Or.inl rfl)).elim
        · exact h
  }, fun u v ↦ ?_⟩
  rw [SimpleGraph.compl_adj, buildCoCompPainting_adj_iff]
  by_cases huv : u = v
  · subst huv
    simp only [ne_eq, not_true_eq_false, false_and, false_iff, not_or]
    exact ⟨by change ¬ (diamondLayer u.1 + 2 ≤ diamondLayer u.1); omega,
      by change ¬ (diamondLayer u.1 + 2 ≤ diamondLayer u.1); omega⟩
  · simp only [huv, ne_eq, not_false_eq_true, true_and, not_not]
    rfl

/-- Case 1 equation for `indepSetToCoCompPainting`. -/
theorem indepSetToCoCompPainting_of_le {x : IndependentSetInstance}
    (h : x.m ≤ x.graph.distinctVertices.length - (coCompActive x.graph).length) :
    indepSetToCoCompPainting x = trivialYesCoComp := by
  unfold indepSetToCoCompPainting; simp [h]

/-- Case 2 equation for `indepSetToCoCompPainting`. -/
theorem indepSetToCoCompPainting_of_gt {x : IndependentSetInstance}
    (h1 : ¬ x.m ≤ x.graph.distinctVertices.length - (coCompActive x.graph).length)
    (h2 : x.graph.distinctVertices.length < x.m) :
    indepSetToCoCompPainting x = trivialNoCoComp := by
  unfold indepSetToCoCompPainting; simp [h1, h2]

/-- Main-branch equation for `indepSetToCoCompPainting`. -/
theorem indepSetToCoCompPainting_of_main {x : IndependentSetInstance}
    (h1 : ¬ x.m ≤ x.graph.distinctVertices.length - (coCompActive x.graph).length)
    (h2 : ¬ x.graph.distinctVertices.length < x.m) :
    indepSetToCoCompPainting x = buildCoCompPainting x := by
  unfold indepSetToCoCompPainting; simp [h1, h2]

/-- `trivialYesCoComp` is paintable within its budget of `1`. -/
theorem trivialYesCoComp_canPaintInLe :
    CanPaintInLe trivialYesCoComp.inst.graph.induced trivialYesCoComp.inst.template
      trivialYesCoComp.bound := by
  refine canPaintInLe_iff.mpr ⟨[⟨Set.univ, 0⟩], isPaintingPlan_iff.mpr ⟨by simp, ?_, ?_⟩, le_rfl⟩
  · intro σ hσ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
    subst hσ
    rw [isPaintingArea_iff]
    refine ⟨⟨⟨0, by simp [trivialYesCoComp]⟩, trivial⟩, fun a b ↦ ?_⟩
    have ha : a.1.1 = 0 := by simpa [trivialYesCoComp] using a.1.2
    have hb : b.1.1 = 0 := by simpa [trivialYesCoComp] using b.1.2
    have hEq : a = b := Subtype.ext (Subtype.ext (ha.trans hb.symm))
    rw [hEq]
  · funext v
    have hv0 : v.1 = 0 := by simpa [trivialYesCoComp] using v.2
    have h0 : trivialYesCoComp.inst.graph.distinctVertices.idxOf 0 = 0 := by
      have hnd : trivialYesCoComp.inst.graph.vertices.Nodup := by simp [trivialYesCoComp]
      rw [distinctVertices_eq_of_nodup _ hnd]
      rfl
    rw [applyPlan_cons, applyPlan_nil, applyStroke_of_mem (Set.mem_univ v),
      totalPainting_apply, PaintingInstance.template_eq_getD, hv0, h0]
    rfl

/-- `trivialNoCoComp` is not paintable within its budget of `0`. -/
theorem trivialNoCoComp_not_canPaintInLe :
    ¬ CanPaintInLe trivialNoCoComp.inst.graph.induced trivialNoCoComp.inst.template
      trivialNoCoComp.bound := by
  intro hpaint
  obtain ⟨P, hP, hle⟩ := canPaintInLe_iff.mp hpaint
  exact hP.ne_nil (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle))

/-- Every instance produced by `indepSetToCoCompPainting` is a co-comparability graph. -/
theorem indepSetToCoCompPainting_isCoComparability (x : IndependentSetInstance) :
    IsCoComparabilityGraph (indepSetToCoCompPainting x).inst.graph.induced := by
  by_cases h1 : x.m ≤ x.graph.distinctVertices.length - (coCompActive x.graph).length
  · rw [indepSetToCoCompPainting_of_le h1]
    exact isCoComparability_trivial 1
  · by_cases h2 : x.graph.distinctVertices.length < x.m
    · rw [indepSetToCoCompPainting_of_gt h1 h2]
      exact isCoComparability_trivial 0
    · rw [indepSetToCoCompPainting_of_main h1 h2]
      exact buildCoCompPainting_isCoComparability x

end Papers.arxiv_2602_00690
