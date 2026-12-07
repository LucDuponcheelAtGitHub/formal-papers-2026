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

public import Papers.arxiv_2602_00690.HardnessCommon

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Tactic.PolyTime
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Papers.arxiv_2602_00690.Equivalence
import Papers.arxiv_2602_00690.HardnessSCS

/-!
# `NP`-Completeness of Miniature Painting on 3-Color Trees (`arXiv:2602.00690v1`)

This module proves the 3-color tree case of Corollary 7 (`cor:painting_hardness`) of Rosenke and
Scheibner (`arXiv:2602.00690v1`): **Miniature Painting** restricted to trees with at most `3`
template colors is `NP`-complete.

The `NP`-hardness reduction is a spider-graph construction from 3-symbol no-repeat Shortest Common
Supersequence (`HardnessSCS.noRepeatThreeSCS_npHard`), analyzed via `Equivalence` (Theorem 6) and
the Shell Flooding Lemma (`HardnessCommon.shell_subseq_of_flooding`,
`HardnessCommon.flooding_of_common_superseq`).

## Main definitions

* `directedEdgeCount`, `isTreeThreeColorsBool`: polynomial-time verifier for 3-color trees.

## Main results

* `miniaturePainting_tree_threeColors_mem_NP`: `NP` membership for 3-color trees.
* `npComplete_miniaturePainting_trees_threeColors`: **Corollary 7 (trees, 3 colors)** —
  **Miniature Painting** on trees with at most `3` colors is `NP`-complete.
-/

public section

namespace Papers.arxiv_2602_00690

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM

/-! ### `NP` membership for 3-color trees -/

section TreeNPMembership

/-- Number of ordered adjacent vertex pairs `(u, v)` among `G.distinctVertices`. -/
def directedEdgeCount (G : Cslib.Complexity.Graph) : ℕ :=
  (G.distinctVertices.flatMap fun u ↦ G.distinctVertices.filter fun v ↦ G.adjBool u v).length

/-- Polynomial-time Boolean recognizer for trees with at most `3` template colors. -/
def isTreeThreeColorsBool (inst : PaintingInstance) : Bool :=
  isConnectedBool inst.graph &&
    decide (directedEdgeCount inst.graph + 2 = 2 * inst.graph.distinctVertices.length) &&
    decide ((usedColorsSorted inst).length ≤ 3)

private theorem directedEdgeCount_eq_two_mul_card_edgeFinset (G : Cslib.Complexity.Graph) :
    directedEdgeCount G = 2 * G.induced.edgeFinset.card := by
  classical
  unfold directedEdgeCount
  set V := G.distinctVertices
  have hnd : V.Nodup := G.nodup_distinctVertices
  have hlen : (V.flatMap fun u ↦ V.filter fun v ↦ G.adjBool u v).length =
      (V.map fun u ↦ (V.filter fun v ↦ G.adjBool u v).length).sum := by
    rw [List.length_flatMap]
  rw [hlen, ← List.sum_toFinset _ hnd]
  have hdeg : ∀ (u : ℕ) (hu : u ∈ V.toFinset),
      (V.filter fun v ↦ G.adjBool u v).length =
        G.induced.degree ⟨u, G.mem_distinctVertices.mp (List.mem_toFinset.mp hu)⟩ := by
    intro u hu
    have huV : u ∈ G.vertices := G.mem_distinctVertices.mp (List.mem_toFinset.mp hu)
    have hndF : (V.filter fun v ↦ G.adjBool u v).Nodup := hnd.filter _
    rw [← List.toFinset_card_of_nodup hndF, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij
      (fun v hv ↦ ⟨v, G.mem_distinctVertices.mp (List.mem_filter.mp (List.mem_toFinset.mp hv)).1⟩)
      ?_ ?_ ?_
    · intro v hv
      have hfv := List.mem_filter.mp (List.mem_toFinset.mp hv)
      rw [SimpleGraph.mem_neighborFinset]
      exact (G.adjBool_eq_true_iff _ _).mp hfv.2
    · intro v₁ _ v₂ _ hEq
      exact congrArg Subtype.val hEq
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      refine ⟨w.1, List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨G.mem_distinctVertices.mpr w.2, (G.adjBool_eq_true_iff _ _).mpr hw⟩), rfl⟩
  have hsum : ∑ u ∈ V.toFinset, (V.filter fun v ↦ G.adjBool u v).length =
      ∑ v : {x // x ∈ G.vertices}, G.induced.degree v := by
    refine Finset.sum_bij
      (fun u hu ↦ ⟨u, G.mem_distinctVertices.mp (List.mem_toFinset.mp hu)⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ hEq; exact congrArg Subtype.val hEq
    · intro v _
      exact ⟨v.1, List.mem_toFinset.mpr (G.mem_distinctVertices.mpr v.2), rfl⟩
    · intro u hu; exact hdeg u hu
  rw [hsum, SimpleGraph.sum_degrees_eq_twice_card_edges]

private theorem isTreeThreeColorsBool_eq_true_iff (inst : PaintingInstance) :
    isTreeThreeColorsBool inst = true ↔
      inst.graph.induced.IsTree ∧ AtMostThreeColors inst := by
  classical
  unfold isTreeThreeColorsBool
  simp only [Bool.and_eq_true, decide_eq_true_eq, isConnectedBool_eq_true_iff,
    ← atMostThreeColors_iff_usedColorsSorted]
  rw [SimpleGraph.isTree_iff_connected_and_card, directedEdgeCount_eq_two_mul_card_edgeFinset]
  have hcardE : Nat.card inst.graph.induced.edgeSet = inst.graph.induced.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    rfl
  have hcardV : Nat.card {x // x ∈ inst.graph.vertices} =
      inst.graph.distinctVertices.length := by
    rw [Nat.card_eq_fintype_card, ← List.toFinset_card_of_nodup inst.graph.nodup_distinctVertices]
    refine Finset.card_bij (fun v _ ↦ v.1) ?_ ?_ ?_
    · intro v _; exact List.mem_toFinset.mpr (inst.graph.mem_distinctVertices.mpr v.2)
    · intro _ _ _ _ hEq; exact Subtype.ext hEq
    · intro u hu
      exact ⟨⟨u, inst.graph.mem_distinctVertices.mp (List.mem_toFinset.mp hu)⟩,
        Finset.mem_univ _, rfl⟩
  rw [hcardE, hcardV]
  have harith :
      2 * inst.graph.induced.edgeFinset.card + 2 = 2 * inst.graph.distinctVertices.length ↔
        inst.graph.induced.edgeFinset.card + 1 = inst.graph.distinctVertices.length := by omega
  rw [harith]

private theorem computableInPolyTime_directedEdgeCount :
    ComputableInPolyTime directedEdgeCount encGraph encUnary := by
  unfold directedEdgeCount
  have hV : ComputableInPolyTime (fun G : Graph ↦ G.distinctVertices) encGraph (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices
  have hflat : ComputableInPolyTime
      (fun G : Graph ↦ G.distinctVertices.flatMap fun u ↦
        G.distinctVertices.filter fun v ↦ G.adjBool u v)
      encGraph (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput (encA := encNat) hV ?_
    have hG1 : ComputableInPolyTime (fun p : Graph × ℕ ↦ p.1) (encPair encGraph encNat) encGraph :=
      ComputableInPolyTime.fst _ _
    have hV1 : ComputableInPolyTime (fun p : Graph × ℕ ↦ p.1.distinctVertices)
        (encPair encGraph encNat) (encList encNat) :=
      Graph.computableInPolyTime_distinctVertices.comp hG1
    refine ComputableInPolyTime.filterWithInput hV1 ?_
    have hG2 : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.1)
        (encPair (encPair encGraph encNat) encNat) encGraph :=
      hG1.comp (ComputableInPolyTime.fst _ _)
    have hu2 : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.2)
        (encPair (encPair encGraph encNat) encNat) encNat :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hv2 : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.2)
        (encPair (encPair encGraph encNat) encNat) encNat :=
      ComputableInPolyTime.snd _ _
    exact Graph.computableInPolyTime_adjBool_comp hG2 hu2 hv2
  exact (ComputableInPolyTime.length_list encNat).comp hflat

private theorem computableInPolyTime_isTreeThreeColorsBool :
    ComputableInPolyTime isTreeThreeColorsBool encPaintingInstance encBool := by
  unfold isTreeThreeColorsBool
  have hG : ComputableInPolyTime (fun inst : PaintingInstance ↦ inst.graph)
      encPaintingInstance encGraph :=
    encPaintingInstance_graph_polyTime ComputableInPolyTime.id'
  have hconn := computableInPolyTime_isConnectedBool.comp hG
  have hdeg := computableInPolyTime_directedEdgeCount.comp hG
  have hVlen := (ComputableInPolyTime.length_list encNat).comp
    (Graph.computableInPolyTime_distinctVertices.comp hG)
  have heq := ComputableInPolyTime.unary_eq'
    (ComputableInPolyTime.unary_add' hdeg (ComputableInPolyTime.const 2))
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hVlen)
  have hcol := ComputableInPolyTime.unary_le'
    ((ComputableInPolyTime.length_list encNat).comp computableInPolyTime_usedColorsSorted)
    (ComputableInPolyTime.const 3)
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hconn heq) hcol

/-- `MiniaturePaintingLang` restricted to 3-color trees lies in `NP`. -/
theorem miniaturePainting_tree_threeColors_mem_NP :
    MiniaturePaintingLang (fun inst ↦ inst.graph.induced.IsTree ∧ AtMostThreeColors inst) ∈
      Cslib.Complexity.NP encPaintingDecisionInstance :=
  miniaturePainting_mem_NP isTreeThreeColorsBool computableInPolyTime_isTreeThreeColorsBool
    (fun inst ↦ (isTreeThreeColorsBool_eq_true_iff inst).symm)

end TreeNPMembership

/-! ### Spider-graph reduction from 3-symbol no-repeat SCS -/

section TreeHardness

/-- Non-root vertices of the spider graph: branch `(i, t)` carries `1 + (i * C + t) * L + r`. -/
private def treeBranchVerts (L C : ℕ) (words : List (List ℕ)) : List ℕ :=
  words.zipIdx.flatMap fun p ↦
    (List.range C).flatMap fun t ↦
      (List.range p.1.length).map fun r ↦ 1 + (p.2 * C + t) * L + r

/-- Non-root template colors aligned 1-to-1 with `treeBranchVerts`. -/
private def treeBranchColors (C : ℕ) (words : List (List ℕ)) : List ℕ :=
  words.zipIdx.flatMap fun p ↦
    (List.range C).flatMap fun _ ↦ p.1

/-- Parent edges of the spider graph connecting every branch vertex to its parent. -/
private def treeBranchEdges (L C : ℕ) (words : List (List ℕ)) : List (ℕ × ℕ) :=
  words.zipIdx.flatMap fun p ↦
    (List.range C).flatMap fun t ↦
      (List.range p.1.length).map fun r ↦
        let base := 1 + (p.2 * C + t) * L
        if decide (r = 0) then (0, base) else (base + r - 1, base + r)

/-- Spider-graph painting instance for a valid 3-symbol no-repeat SCS instance. -/
private def buildTreePainting (x : NoRepeatThreeSCSInstance) : PaintingDecisionInstance :=
  let C := x.bound + 1
  let L := x.words.flatten.length
  ⟨⟨⟨0 :: treeBranchVerts L C x.words, treeBranchEdges L C x.words⟩,
    2 :: treeBranchColors C x.words⟩, x.bound + 1⟩

/-- Polynomial-time reduction from `NoRepeatThreeSCSLang` to 3-color tree **Miniature Painting**. -/
private def scsToTreePainting (x : NoRepeatThreeSCSInstance) : PaintingDecisionInstance :=
  if !isValidNoRepeatThreeSCS x then ⟨⟨⟨[0], []⟩, [0]⟩, 0⟩
  else buildTreePainting x

private theorem computableInPolyTime_treeBranchFlatMap {α : Type} {encOut : α ↪ List Bool}
    {g : (NoRepeatThreeSCSInstance × (List ℕ × ℕ)) × ℕ → List α}
    (hg : ComputableInPolyTime g
      (encPair (encPair encNoRepeatThreeSCS (encPair encUnaryWord encUnary)) encUnary)
      (encList encOut)) :
    ComputableInPolyTime
      (fun x : NoRepeatThreeSCSInstance ↦
        x.words.zipIdx.flatMap fun p ↦ (List.range (x.bound + 1)).flatMap fun t ↦ g ((x, p), t))
      encNoRepeatThreeSCS (encList encOut) := by
  have hw := encNoRepeatThreeSCS_words_polyTime ComputableInPolyTime.id'
  have hb := encNoRepeatThreeSCS_bound_polyTime ComputableInPolyTime.id'
  have hC := ComputableInPolyTime.unary_add' hb (ComputableInPolyTime.const 1)
  have hzip := (ComputableInPolyTime.zipIdx encUnaryWord).comp hw
  set e1 := encPair encNoRepeatThreeSCS (encPair encUnaryWord encUnary)
  refine ComputableInPolyTime.flatMapWithInput (encA := encPair encUnaryWord encUnary) hzip ?_
  have hx1 : ComputableInPolyTime (fun q : NoRepeatThreeSCSInstance × (List ℕ × ℕ) ↦ q.1)
      e1 encNoRepeatThreeSCS := ComputableInPolyTime.fst _ _
  exact ComputableInPolyTime.flatMapWithInput (encA := encUnary)
    (ComputableInPolyTime.range.comp (hC.comp hx1)) hg

private theorem computableInPolyTime_treeBranchVerts :
    ComputableInPolyTime
      (fun x : NoRepeatThreeSCSInstance ↦
        treeBranchVerts x.words.flatten.length (x.bound + 1) x.words)
      encNoRepeatThreeSCS (encList encNat) := by
  unfold treeBranchVerts
  have hw := encNoRepeatThreeSCS_words_polyTime ComputableInPolyTime.id'
  have hb := encNoRepeatThreeSCS_bound_polyTime ComputableInPolyTime.id'
  have hC := ComputableInPolyTime.unary_add' hb (ComputableInPolyTime.const 1)
  have hL := (ComputableInPolyTime.length_list encUnary).comp
    ((ComputableInPolyTime.flatten encUnary).comp hw)
  set e1 := encPair encNoRepeatThreeSCS (encPair encUnaryWord encUnary)
  set e2 := encPair e1 encUnary
  set e3 := encPair e2 encUnary
  refine computableInPolyTime_treeBranchFlatMap
    (g := fun s ↦ (List.range s.1.2.1.length).map fun r ↦
      1 + (s.1.2.2 * (s.1.1.bound + 1) + s.2) * s.1.1.words.flatten.length + r) ?_
  have hq2 : ComputableInPolyTime
      (fun s : (NoRepeatThreeSCSInstance × (List ℕ × ℕ)) × ℕ ↦ s.1) e2 e1 :=
    ComputableInPolyTime.fst _ _
  have hwlen2 : ComputableInPolyTime
      (fun s : (NoRepeatThreeSCSInstance × (List ℕ × ℕ)) × ℕ ↦ s.1.2.1.length) e2 encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp
      ((ComputableInPolyTime.fst encUnaryWord encUnary).comp
        ((ComputableInPolyTime.snd _ _).comp hq2))
  refine ComputableInPolyTime.mapWithInput (encA := encUnary)
    (ComputableInPolyTime.range.comp hwlen2) ?_
  have hs3 : ComputableInPolyTime
      (fun u : ((NoRepeatThreeSCSInstance × (List ℕ × ℕ)) × ℕ) × ℕ ↦ u.1) e3 e2 :=
    ComputableInPolyTime.fst _ _
  have hq3 := hq2.comp hs3
  have hx3 := (ComputableInPolyTime.fst _ _).comp hq3
  have hi3 : ComputableInPolyTime
      (fun u : ((NoRepeatThreeSCSInstance × (List ℕ × ℕ)) × ℕ) × ℕ ↦ u.1.1.2.2) e3 encUnary :=
    (ComputableInPolyTime.snd encUnaryWord encUnary).comp
      ((ComputableInPolyTime.snd _ _).comp hq3)
  have ht3 : ComputableInPolyTime
      (fun u : ((NoRepeatThreeSCSInstance × (List ℕ × ℕ)) × ℕ) × ℕ ↦ u.1.2) e3 encUnary :=
    (ComputableInPolyTime.snd e1 encUnary).comp hs3
  have hr3 : ComputableInPolyTime
      (fun u : ((NoRepeatThreeSCSInstance × (List ℕ × ℕ)) × ℕ) × ℕ ↦ u.2) e3 encUnary :=
    ComputableInPolyTime.snd _ _
  have hid_u := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' hi3 (hC.comp hx3)) ht3)
        (hL.comp hx3)))
    hr3
  exact ComputableInPolyTime.unary_to_binary.comp hid_u

private theorem computableInPolyTime_treeBranchColors :
    ComputableInPolyTime
      (fun x : NoRepeatThreeSCSInstance ↦ treeBranchColors (x.bound + 1) x.words)
      encNoRepeatThreeSCS (encList encNat) := by
  unfold treeBranchColors
  set e1 := encPair encNoRepeatThreeSCS (encPair encUnaryWord encUnary)
  set e2 := encPair e1 encUnary
  refine computableInPolyTime_treeBranchFlatMap (g := fun s ↦ s.1.2.1) ?_
  have hword2 : ComputableInPolyTime
      (fun s : (NoRepeatThreeSCSInstance × (List ℕ × ℕ)) × ℕ ↦ s.1.2.1) e2 encUnaryWord :=
    (ComputableInPolyTime.fst encUnaryWord encUnary).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst e1 encUnary))
  have hconv : ComputableInPolyTime (fun w : List ℕ ↦ w) encUnaryWord (encList encNat) := by
    have h := ComputableInPolyTime.mapWithInput (encA := encUnary)
      (f := fun (_ : List ℕ) (a : ℕ) ↦ a)
      (ComputableInPolyTime.id' (encIn := encUnaryWord))
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encUnaryWord encUnary))
    simpa [List.map_id] using h
  exact hconv.comp hword2

private theorem computableInPolyTime_treeBranchEdges :
    ComputableInPolyTime
      (fun x : NoRepeatThreeSCSInstance ↦
        treeBranchEdges x.words.flatten.length (x.bound + 1) x.words)
      encNoRepeatThreeSCS (encList (encPair encNat encNat)) := by
  unfold treeBranchEdges
  have hw := encNoRepeatThreeSCS_words_polyTime ComputableInPolyTime.id'
  have hb := encNoRepeatThreeSCS_bound_polyTime ComputableInPolyTime.id'
  have hC := ComputableInPolyTime.unary_add' hb (ComputableInPolyTime.const 1)
  have hL := (ComputableInPolyTime.length_list encUnary).comp
    ((ComputableInPolyTime.flatten encUnary).comp hw)
  set e1 := encPair encNoRepeatThreeSCS (encPair encUnaryWord encUnary)
  set e2 := encPair e1 encUnary
  set e3 := encPair e2 encUnary
  refine computableInPolyTime_treeBranchFlatMap
    (g := fun s ↦ (List.range s.1.2.1.length).map fun r ↦
      let base := 1 + (s.1.2.2 * (s.1.1.bound + 1) + s.2) * s.1.1.words.flatten.length
      if decide (r = 0) then (0, base) else (base + r - 1, base + r)) ?_
  have hq2 : ComputableInPolyTime
      (fun s : (NoRepeatThreeSCSInstance × (List ℕ × ℕ)) × ℕ ↦ s.1) e2 e1 :=
    ComputableInPolyTime.fst _ _
  have hwlen2 : ComputableInPolyTime
      (fun s : (NoRepeatThreeSCSInstance × (List ℕ × ℕ)) × ℕ ↦ s.1.2.1.length) e2 encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp
      ((ComputableInPolyTime.fst encUnaryWord encUnary).comp
        ((ComputableInPolyTime.snd _ _).comp hq2))
  refine ComputableInPolyTime.mapWithInput (encA := encUnary)
    (ComputableInPolyTime.range.comp hwlen2) ?_
  have hs3 : ComputableInPolyTime
      (fun u : ((NoRepeatThreeSCSInstance × (List ℕ × ℕ)) × ℕ) × ℕ ↦ u.1) e3 e2 :=
    ComputableInPolyTime.fst _ _
  have hq3 := hq2.comp hs3
  have hx3 := (ComputableInPolyTime.fst _ _).comp hq3
  have hi3 : ComputableInPolyTime
      (fun u : ((NoRepeatThreeSCSInstance × (List ℕ × ℕ)) × ℕ) × ℕ ↦ u.1.1.2.2) e3 encUnary :=
    (ComputableInPolyTime.snd encUnaryWord encUnary).comp
      ((ComputableInPolyTime.snd _ _).comp hq3)
  have ht3 : ComputableInPolyTime
      (fun u : ((NoRepeatThreeSCSInstance × (List ℕ × ℕ)) × ℕ) × ℕ ↦ u.1.2) e3 encUnary :=
    (ComputableInPolyTime.snd e1 encUnary).comp hs3
  have hr3 : ComputableInPolyTime
      (fun u : ((NoRepeatThreeSCSInstance × (List ℕ × ℕ)) × ℕ) × ℕ ↦ u.2) e3 encUnary :=
    ComputableInPolyTime.snd _ _
  have hbase_u := ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1)
    (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' hi3 (hC.comp hx3)) ht3)
      (hL.comp hx3))
  have hcur_u := ComputableInPolyTime.unary_add' hbase_u hr3
  have hprev_u := ComputableInPolyTime.unary_sub' hcur_u (ComputableInPolyTime.const 1)
  have hbase_b := ComputableInPolyTime.unary_to_binary.comp hbase_u
  have hcur_b := ComputableInPolyTime.unary_to_binary.comp hcur_u
  have hprev_b := ComputableInPolyTime.unary_to_binary.comp hprev_u
  have his0 := ComputableInPolyTime.unary_eq' hr3 (ComputableInPolyTime.const 0)
  exact ComputableInPolyTime.ite' his0
    (ComputableInPolyTime.pair (enc := encPair encNat encNat)
      (ComputableInPolyTime.const (encOut := encNat) 0) hbase_b)
    (ComputableInPolyTime.pair (enc := encPair encNat encNat) hprev_b hcur_b)

private theorem computableInPolyTime_scsToTreePainting :
    ComputableInPolyTime scsToTreePainting encNoRepeatThreeSCS encPaintingDecisionInstance := by
  unfold scsToTreePainting
  have hval := ComputableInPolyTime.bool_not.comp computableInPolyTime_isValidNoRepeatThreeSCS
  have hbuild : ComputableInPolyTime buildTreePainting encNoRepeatThreeSCS
      encPaintingDecisionInstance := by
    unfold buildTreePainting
    have hb := encNoRepeatThreeSCS_bound_polyTime ComputableInPolyTime.id'
    have hC := ComputableInPolyTime.unary_add' hb (ComputableInPolyTime.const 1)
    have hverts := ComputableInPolyTime.cons' (ComputableInPolyTime.const 0)
      computableInPolyTime_treeBranchVerts
    have hcols := ComputableInPolyTime.cons' (ComputableInPolyTime.const 2)
      computableInPolyTime_treeBranchColors
    have hgraph := encGraph_mk_polyTime hverts computableInPolyTime_treeBranchEdges
    have hinst := encPaintingInstance_mk_polyTime hgraph hcols
    exact encPaintingDecisionInstance_mk_polyTime hinst
      (ComputableInPolyTime.unary_to_binary.comp hC)
  exact ComputableInPolyTime.ite' hval
    (ComputableInPolyTime.const (⟨⟨⟨[0], []⟩, [0]⟩, 0⟩ : PaintingDecisionInstance)) hbuild

private theorem zip_flatMap_eq {α β γ : Type*} (l : List α) (f : α → List β) (g : α → List γ)
    (hlen : ∀ a ∈ l, (f a).length = (g a).length) :
    (l.flatMap f).zip (l.flatMap g) = l.flatMap fun a ↦ (f a).zip (g a) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons]
    rw [List.zip_append (hlen a List.mem_cons_self),
      ih (fun x hx ↦ hlen x (List.mem_cons_of_mem a hx))]

private theorem getD_idxOf_of_mem_zip {V Cols : List ℕ} (hnd : V.Nodup) {v c : ℕ}
    (hmem : (v, c) ∈ V.zip Cols) : Cols.getD (V.idxOf v) 0 = c := by
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
  simp only [List.length_zip, lt_min_iff] at hk
  rw [List.getElem_zip] at hget
  have hv : V[k]'hk.1 = v := (Prod.mk.inj hget).1
  have hc : Cols[k]'hk.2 = c := (Prod.mk.inj hget).2
  have hidx : V.idxOf v = k := by rw [← hv]; exact List.Nodup.idxOf_getElem hnd k hk.1
  rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk.2, Option.getD_some, hc]

private theorem branch_id_inj {L C i₁ t₁ r₁ i₂ t₂ r₂ : ℕ}
    (ht₁ : t₁ < C) (ht₂ : t₂ < C) (hr₁ : r₁ < L) (hr₂ : r₂ < L)
    (hEq : 1 + (i₁ * C + t₁) * L + r₁ = 1 + (i₂ * C + t₂) * L + r₂) :
    i₁ = i₂ ∧ t₁ = t₂ ∧ r₁ = r₂ := by
  have hq : i₁ * C + t₁ = i₂ * C + t₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (i₁ * C + t₁ + 1) * L ≤ (i₂ * C + t₂) * L := Nat.mul_le_mul_right L hlt
      rw [Nat.add_mul, one_mul] at this
      omega
    · have : (i₂ * C + t₂ + 1) * L ≤ (i₁ * C + t₁) * L := Nat.mul_le_mul_right L hgt
      rw [Nat.add_mul, one_mul] at this
      omega
  have hr : r₁ = r₂ := by rw [hq] at hEq; omega
  have hi : i₁ = i₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (i₁ + 1) * C ≤ i₂ * C := Nat.mul_le_mul_right C hlt
      rw [Nat.add_mul, one_mul] at this
      omega
    · have : (i₂ + 1) * C ≤ i₁ * C := Nat.mul_le_mul_right C hgt
      rw [Nat.add_mul, one_mul] at this
      omega
  exact ⟨hi, by rw [hi] at hq; omega, hr⟩

private theorem length_le_flatten {words : List (List ℕ)} {w : List ℕ} (hw : w ∈ words) :
    w.length ≤ words.flatten.length := by
  induction words with
  | nil => cases hw
  | cons a as ih =>
    simp only [List.flatten_cons, List.length_append]
    rcases List.mem_cons.mp hw with rfl | hmem
    · omega
    · have := ih hmem; omega

private theorem nodup_buildTreePainting_verts (x : NoRepeatThreeSCSInstance) :
    (buildTreePainting x).inst.graph.vertices.Nodup := by
  change (0 :: treeBranchVerts x.words.flatten.length (x.bound + 1) x.words).Nodup
  set L := x.words.flatten.length
  set C := x.bound + 1
  rw [List.nodup_cons]
  refine ⟨?_, ?_⟩
  · intro h0
    unfold treeBranchVerts at h0
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h0
    rcases h0 with ⟨_, _, _, _, _, _, hEq⟩
    omega
  · unfold treeBranchVerts
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, i⟩ hwi
      have hw_mem : w ∈ x.words := by
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hwi
        simp only [List.length_zipIdx] at hk
        rw [List.getElem_zipIdx] at hget
        have hw : x.words[k]'hk = w := (Prod.mk.inj hget).1
        exact hw ▸ List.getElem_mem hk
      have hwL : w.length ≤ L := length_le_flatten hw_mem
      rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro t _
        exact List.nodup_range.map fun a b hEq ↦ by omega
      · refine List.nodup_range.pairwise_of_forall_ne fun t₁ ht₁ t₂ ht₂ hne ↦ ?_
        change List.Disjoint _ _
        rw [List.disjoint_left]
        intro v hv₁ hv₂
        simp only [List.mem_map, List.mem_range] at hv₁ hv₂ ht₁ ht₂
        rcases hv₁ with ⟨r₁, hr₁, rfl⟩
        rcases hv₂ with ⟨r₂, hr₂, hEq⟩
        have ⟨_, ht_eq, _⟩ :=
          branch_id_inj ht₂ ht₁ (by omega) (by omega) hEq
        exact hne ht_eq.symm
    · have hnd_zip : x.words.zipIdx.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro a b hEq
        simp only [List.getElem_zipIdx, Prod.mk.injEq] at hEq
        exact Fin.ext (by omega)
      refine hnd_zip.pairwise_of_forall_ne fun p₁ hp₁ p₂ hp₂ hne ↦ ?_
      have hi_ne : p₁.2 ≠ p₂.2 := by
        intro hi
        obtain ⟨k₁, hk₁, hget₁⟩ := List.mem_iff_getElem.mp hp₁
        obtain ⟨k₂, hk₂, hget₂⟩ := List.mem_iff_getElem.mp hp₂
        simp only [List.length_zipIdx] at hk₁ hk₂
        rw [List.getElem_zipIdx] at hget₁ hget₂
        have hk1 : k₁ = p₁.2 := by simpa using (Prod.mk.inj hget₁).2
        have hk2 : k₂ = p₂.2 := by simpa using (Prod.mk.inj hget₂).2
        have hkEq : k₁ = k₂ := by omega
        subst hkEq
        exact hne (hget₁.symm.trans hget₂)
      have hw_le : ∀ p ∈ x.words.zipIdx, p.1.length ≤ L := by
        intro p hp
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hp
        simp only [List.length_zipIdx] at hk
        rw [List.getElem_zipIdx] at hget
        have hw : x.words[k]'hk = p.1 := (Prod.mk.inj hget).1
        exact hw ▸ length_le_flatten (List.getElem_mem hk)
      have hw1L := hw_le p₁ hp₁
      have hw2L := hw_le p₂ hp₂
      change List.Disjoint _ _
      rw [List.disjoint_left]
      intro v hv₁ hv₂
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hv₁ hv₂
      rcases hv₁ with ⟨t₁, ht₁, r₁, hr₁, rfl⟩
      rcases hv₂ with ⟨t₂, ht₂, r₂, hr₂, hEq⟩
      have ⟨hi_eq, _, _⟩ :=
        branch_id_inj ht₂ ht₁ (by omega) (by omega) hEq
      exact hi_ne hi_eq.symm

private theorem mem_scsToTreePainting_iff (x : NoRepeatThreeSCSInstance) :
    scsToTreePainting x ∈
        MiniaturePaintingLang (fun inst ↦ inst.graph.induced.IsTree ∧ AtMostThreeColors inst) ↔
      x ∈ NoRepeatThreeSCSLang := by
  unfold scsToTreePainting
  by_cases hval : isValidNoRepeatThreeSCS x = true
  · simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hwords_valid : ∀ w ∈ x.words, IsValidNoRepeatThreeWord w :=
      (isValidNoRepeatThreeSCS_eq_true_iff x).mp hval
    set d := buildTreePainting x
    set inst := d.inst
    set G := inst.graph
    set L := x.words.flatten.length
    set C := x.bound + 1
    have hndV : G.vertices.Nodup := nodup_buildTreePainting_verts x
    have hdist : G.distinctVertices = G.vertices := distinctVertices_eq_of_nodup G hndV
    have hmem0 : 0 ∈ G.vertices := List.mem_cons_self
    let root : {v // v ∈ G.vertices} := ⟨0, hmem0⟩
    have hmem_vtx_iff : ∀ u : ℕ, u ∈ G.vertices ↔
        u = 0 ∨ ∃ (i : ℕ) (hi : i < x.words.length) (t : ℕ), t < C ∧
          ∃ r < (x.words[i]'hi).length, u = 1 + (i * C + t) * L + r := by
      intro u
      change u ∈ 0 :: treeBranchVerts L C x.words ↔ _
      simp only [List.mem_cons, treeBranchVerts, List.mem_flatMap, List.mem_map, List.mem_range]
      constructor
      · rintro (rfl | ⟨⟨w, i⟩, hwi, t, ht, r, hr, rfl⟩)
        · exact Or.inl rfl
        · right
          obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hwi
          simp only [List.length_zipIdx] at hk
          rw [List.getElem_zipIdx] at hget
          have hw : x.words[k]'hk = w := (Prod.mk.inj hget).1
          have hi : k = i := by simpa using (Prod.mk.inj hget).2
          subst hi; subst hw
          exact ⟨k, hk, t, ht, r, hr, rfl⟩
      · rintro (rfl | ⟨i, hi, t, ht, r, hr, rfl⟩)
        · exact Or.inl rfl
        · right
          refine ⟨(x.words[i]'hi, i), ?_, t, ht, r, hr, rfl⟩
          exact List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hi])
    have hmem_edge_iff : ∀ a b : ℕ, (a, b) ∈ G.edges ↔
        ∃ (i : ℕ) (hi : i < x.words.length) (t : ℕ), t < C ∧
          ∃ r < (x.words[i]'hi).length,
            b = 1 + (i * C + t) * L + r ∧
            a = if r = 0 then 0 else 1 + (i * C + t) * L + r - 1 := by
      intro a b
      change (a, b) ∈ treeBranchEdges L C x.words ↔ _
      simp only [treeBranchEdges, List.mem_flatMap, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨⟨w, i⟩, hwi, t, ht, r, hr, hEq⟩
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hwi
        simp only [List.length_zipIdx] at hk
        rw [List.getElem_zipIdx] at hget
        have hw : x.words[k]'hk = w := (Prod.mk.inj hget).1
        have hi : k = i := by simpa using (Prod.mk.inj hget).2
        subst hi; subst hw
        refine ⟨k, hk, t, ht, r, hr, ?_⟩
        by_cases hr0 : r = 0
        · simp only [hr0, decide_true, ↓reduceIte, Prod.mk.injEq] at hEq ⊢
          exact ⟨by omega, hEq.1.symm⟩
        · simp only [hr0, decide_false, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq ⊢
          exact ⟨hEq.2.symm, hEq.1.symm⟩
      · rintro ⟨i, hi, t, ht, r, hr, rfl, rfl⟩
        refine ⟨(x.words[i]'hi, i),
          List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hi]), t, ht, r, hr,
          ?_⟩
        by_cases hr0 : r = 0
        · simp [hr0]
        · simp [hr0]
    have hbr_mem : ∀ (i : ℕ) (hi : i < x.words.length) (t : ℕ), t < C →
        ∀ r < (x.words[i]'hi).length, 1 + (i * C + t) * L + r ∈ G.vertices :=
      fun i hi t ht r hr ↦ (hmem_vtx_iff _).mpr (Or.inr ⟨i, hi, t, ht, r, hr, rfl⟩)
    -- Template color on every vertex.
    have htmpl_root : inst.template root = 2 := by
      change inst.colors.getD (G.distinctVertices.idxOf 0) 0 = 2
      rw [hdist]
      exact getD_idxOf_of_mem_zip hndV List.mem_cons_self
    have htmpl_br : ∀ (i : ℕ) (hi : i < x.words.length) (t : ℕ) (ht : t < C)
        (r : ℕ) (hr : r < (x.words[i]'hi).length),
        inst.template ⟨1 + (i * C + t) * L + r, hbr_mem i hi t ht r hr⟩ =
          (x.words[i]'hi)[r]'hr := by
      intro i hi t ht r hr
      change inst.colors.getD (G.distinctVertices.idxOf (1 + (i * C + t) * L + r)) 0 = _
      rw [hdist]
      refine getD_idxOf_of_mem_zip hndV ?_
      change (1 + (i * C + t) * L + r, (x.words[i]'hi)[r]'hr) ∈
        (0, 2) :: (treeBranchVerts L C x.words).zip (treeBranchColors C x.words)
      refine List.mem_cons_of_mem _ ?_
      unfold treeBranchVerts treeBranchColors
      rw [zip_flatMap_eq]
      · rw [List.mem_flatMap]
        refine ⟨(x.words[i]'hi, i),
          List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hi]), ?_⟩
        rw [zip_flatMap_eq]
        · rw [List.mem_flatMap]
          refine ⟨t, List.mem_range.mpr ht, ?_⟩
          rw [List.mem_iff_getElem]
          refine ⟨r, by simp [hr], ?_⟩
          simp [List.getElem_zip]
        · intro _ _; simp
      · intro p _; simp
    -- Connectedness of `G.induced`.
    have hreach_root : ∀ (i : ℕ) (hi : i < x.words.length) (t : ℕ) (ht : t < C)
        (r : ℕ) (hr : r < (x.words[i]'hi).length),
        G.induced.Reachable root ⟨1 + (i * C + t) * L + r, hbr_mem i hi t ht r hr⟩ := by
      intro i hi t ht r
      induction r with
      | zero =>
        intro hr
        have hadj : G.induced.Adj root ⟨1 + (i * C + t) * L + 0, hbr_mem i hi t ht 0 hr⟩ := by
          refine ⟨by intro hEq; dsimp [root] at hEq; omega, ?_⟩
          left
          exact (hmem_edge_iff 0 _).mpr ⟨i, hi, t, ht, 0, hr, rfl, rfl⟩
        exact hadj.reachable
      | succ r' ih =>
        intro hr
        have hprev := ih (by omega)
        have hadj : G.induced.Adj ⟨1 + (i * C + t) * L + r', hbr_mem i hi t ht r' (by omega)⟩
            ⟨1 + (i * C + t) * L + (r' + 1), hbr_mem i hi t ht (r' + 1) hr⟩ := by
          refine ⟨by intro hEq; dsimp at hEq; omega, ?_⟩
          left
          exact (hmem_edge_iff _ _).mpr ⟨i, hi, t, ht, r' + 1, hr, rfl, by simp⟩
        exact hprev.trans hadj.reachable
    have hconn : G.induced.Connected := by
      have : Nonempty {v // v ∈ G.vertices} := ⟨root⟩
      refine ⟨fun u v ↦ ?_⟩
      have hu : G.induced.Reachable root u := by
        rcases (hmem_vtx_iff u.1).mp u.2 with h0 | ⟨i, hi, t, ht, r, hr, hEq⟩
        · have : u = root := Subtype.ext h0; subst this; exact SimpleGraph.Reachable.refl _
        · have : u = ⟨1 + (i * C + t) * L + r, hbr_mem i hi t ht r hr⟩ := Subtype.ext hEq
          rw [this]; exact hreach_root i hi t ht r hr
      have hv : G.induced.Reachable root v := by
        rcases (hmem_vtx_iff v.1).mp v.2 with h0 | ⟨i, hi, t, ht, r, hr, hEq⟩
        · have : v = root := Subtype.ext h0; subst this; exact SimpleGraph.Reachable.refl _
        · have : v = ⟨1 + (i * C + t) * L + r, hbr_mem i hi t ht r hr⟩ := Subtype.ext hEq
          rw [this]; exact hreach_root i hi t ht r hr
      exact hu.symm.trans hv
    -- `G.induced` is a tree: edges biject with non-root vertices via child endpoint.
    have htree : G.induced.IsTree := by
      classical
      rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨hconn, ?_⟩
      have hparent : ∀ v : {w // w ∈ G.vertices}, v.1 ≠ 0 →
          ∃ p : {w // w ∈ G.vertices}, p.1 < v.1 ∧ (p.1, v.1) ∈ G.edges := by
        intro v hv0
        rcases (hmem_vtx_iff v.1).mp v.2 with h0 | ⟨i, hi, t, ht, r, hr, hEq⟩
        · exact (hv0 h0).elim
        · by_cases hr0 : r = 0
          · refine ⟨root, by dsimp [root]; omega, ?_⟩
            exact (hmem_edge_iff 0 v.1).mpr ⟨i, hi, t, ht, 0, hr0 ▸ hr, by omega, rfl⟩
          · refine ⟨⟨1 + (i * C + t) * L + (r - 1), hbr_mem i hi t ht (r - 1) (by omega)⟩,
              by dsimp; omega, ?_⟩
            exact (hmem_edge_iff _ v.1).mpr
              ⟨i, hi, t, ht, r, hr, hEq, by simp [hr0]; omega⟩
      have hedge_lt : ∀ a b, (a, b) ∈ G.edges → a < b := by
        intro a b hab
        rcases (hmem_edge_iff a b).mp hab with ⟨i, hi, t, ht, r, hr, rfl, rfl⟩
        split_ifs <;> omega
      have hparent_uniq : ∀ a₁ a₂ b, (a₁, b) ∈ G.edges → (a₂, b) ∈ G.edges → a₁ = a₂ := by
        intro a₁ a₂ b h1 h2
        rcases (hmem_edge_iff a₁ b).mp h1 with ⟨i₁, hi₁, t₁, ht₁, r₁, hr₁, hb1, rfl⟩
        rcases (hmem_edge_iff a₂ b).mp h2 with ⟨i₂, hi₂, t₂, ht₂, r₂, hr₂, hb2, rfl⟩
        have hL1 : (x.words[i₁]'hi₁).length ≤ L := length_le_flatten (List.getElem_mem hi₁)
        have hL2 : (x.words[i₂]'hi₂).length ≤ L := length_le_flatten (List.getElem_mem hi₂)
        have ⟨hiEq, htEq, hrEq⟩ :=
          branch_id_inj ht₁ ht₂ (by omega) (by omega) (hb1.symm.trans hb2)
        subst hiEq; subst htEq; subst hrEq; rfl
      have hcard_eq : Nat.card G.induced.edgeSet =
          Nat.card {v : {w // w ∈ G.vertices} // v ≠ root} := by
        refine Nat.card_congr (Equiv.ofBijective
          (fun v : {v : {w // w ∈ G.vertices} // v ≠ root} ↦
            have hv0 : v.1.1 ≠ 0 := fun h ↦ v.2 (Subtype.ext h)
            let p := (hparent v.1 hv0).choose
            have hp := (hparent v.1 hv0).choose_spec
            (⟨s(p, v.1), ⟨fun hEq ↦ by
              have hp1 : p.1 < v.1.1 := hp.1
              dsimp at hEq; omega, Or.inl hp.2⟩⟩ : G.induced.edgeSet))
          ⟨?_, ?_⟩).symm
        · intro v₁ v₂ hEq
          have hsEq : s((hparent v₁.1 (fun h ↦ v₁.2 (Subtype.ext h))).choose, v₁.1) =
              s((hparent v₂.1 (fun h ↦ v₂.2 (Subtype.ext h))).choose, v₂.1) :=
            congrArg Subtype.val hEq
          have hp1 := (hparent v₁.1 (fun h ↦ v₁.2 (Subtype.ext h))).choose_spec.1
          have hp2 := (hparent v₂.1 (fun h ↦ v₂.2 (Subtype.ext h))).choose_spec.1
          rw [Sym2.eq_iff] at hsEq
          rcases hsEq with ⟨_, hv⟩ | ⟨h1, h2⟩
          · exact Subtype.ext hv
          · have := congrArg Subtype.val h1; have := congrArg Subtype.val h2; omega
        · rintro ⟨e, he⟩
          induction e using Sym2.ind with
          | _ u w =>
            rcases he.2 with huw | hwu
            · have hlt : u.1 < w.1 := hedge_lt u.1 w.1 huw
              have hw0 : w ≠ root := fun h ↦ by
                have := congrArg Subtype.val h; dsimp [root] at this; omega
              refine ⟨⟨w, hw0⟩, Subtype.ext ?_⟩
              have hp := (hparent w (fun h ↦ hw0 (Subtype.ext h))).choose_spec.2
              have huEq : (hparent w (fun h ↦ hw0 (Subtype.ext h))).choose = u :=
                Subtype.ext (hparent_uniq _ _ _ hp huw)
              dsimp only
              rw [huEq]
            · have hlt : w.1 < u.1 := hedge_lt w.1 u.1 hwu
              have hu0 : u ≠ root := fun h ↦ by
                have := congrArg Subtype.val h; dsimp [root] at this; omega
              refine ⟨⟨u, hu0⟩, Subtype.ext ?_⟩
              have hp := (hparent u (fun h ↦ hu0 (Subtype.ext h))).choose_spec.2
              have hwEq : (hparent u (fun h ↦ hu0 (Subtype.ext h))).choose = w :=
                Subtype.ext (hparent_uniq _ _ _ hp hwu)
              dsimp only
              rw [hwEq, Sym2.eq_swap]
      rw [hcard_eq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      have hcard_ne : Fintype.card {v : {w // w ∈ G.vertices} // v ≠ root} + 1 =
          Fintype.card {w // w ∈ G.vertices} := by
        have h := Fintype.card_subtype_compl (p := fun v : {w // w ∈ G.vertices} ↦ v = root)
        change Fintype.card {v : {w // w ∈ G.vertices} // v ≠ root} = _ at h
        have h1 : Fintype.card {v : {w // w ∈ G.vertices} // v = root} = 1 :=
          Fintype.card_unique
        have hpos : 0 < Fintype.card {w // w ∈ G.vertices} := Fintype.card_pos_iff.mpr ⟨root⟩
        omega
      exact hcard_ne
    -- At most 3 colors: every template color lies in `{0, 1, 2}`.
    have h3col : AtMostThreeColors inst := by
      rw [atMostThreeColors_iff_usedColorsSorted,
        ← List.toFinset_card_of_nodup (nodup_usedColorsSorted inst)]
      have hsub : (usedColorsSorted inst).toFinset ⊆ ({0, 1, 2} : Finset ℕ) := by
        intro c hc
        obtain ⟨v, rfl⟩ := (mem_usedColorsSorted_iff inst c).mp (List.mem_toFinset.mp hc)
        rcases (hmem_vtx_iff v.1).mp v.2 with h0 | ⟨i, hi, t, ht, r, hr, hEq⟩
        · have hv : v = root := Subtype.ext h0
          rw [hv, htmpl_root]; decide
        · have hv : v = ⟨1 + (i * C + t) * L + r, hbr_mem i hi t ht r hr⟩ := Subtype.ext hEq
          rw [hv, htmpl_br i hi t ht r hr]
          have hlt := ((isValidNoRepeatThreeWord_iff _).mp
            (hwords_valid _ (List.getElem_mem hi))).1 _ (List.getElem_mem hr)
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
      exact (Finset.card_le_card hsub).trans (by decide)
    -- Main equivalence via Theorem 6 (`canPaintInLe_succ_iff_canFloodInLe`) + Shell Flooding Lemma.
    rw [mem_miniaturePaintingLang_iff, mem_noRepeatThreeSCSLang_iff]
    change (G.induced.IsTree ∧ AtMostThreeColors inst) ∧
        CanPaintInLe G.induced inst.template (x.bound + 1) ↔ _
    rw [canPaintInLe_succ_iff_canFloodInLe hconn inst.template x.bound]
    -- Helper shell family for branch `(i, t)`.
    let branchShell (i : ℕ) (hi : i < x.words.length) (t : ℕ) (ht : t < C) :
        ℕ → Set {v // v ∈ G.vertices}
      | 0 => {root}
      | r + 1 =>
        if hr : r < (x.words[i]'hi).length then
          {⟨1 + (i * C + t) * L + r, hbr_mem i hi t ht r hr⟩}
        else ∅
    have hshell_ok : ∀ (i : ℕ) (hi : i < x.words.length) (t : ℕ) (ht : t < C),
        let S := branchShell i hi t ht
        let w := x.words[i]'hi
        root ∈ S 0 ∧
        (G.induced.induce (S 0)).Preconnected ∧
        (∀ v ∈ S 0, inst.template v = inst.template root) ∧
        (∀ r (hr : r < w.length), ∀ v ∈ S (r + 1), inst.template v = w[r]) ∧
        (∀ r, r < w.length → (S (r + 1)).Nonempty) ∧
        (∀ r, r < w.length → ∀ v ∈ S (r + 1), ∃ u ∈ S r, G.induced.Adj u v) ∧
        (∀ r (hr : r < w.length), ∀ v ∈ S (r + 1), ∀ u, G.induced.Adj v u →
          u ∈ S r ∨ u ∈ S (r + 1) ∨ (r + 1 < w.length ∧ u ∈ S (r + 2))) := by
      intro i hi t ht
      dsimp only
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rintro ⟨a, ha⟩ ⟨b, hb⟩
        have hEq : a = b := (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm
        subst hEq; exact SimpleGraph.Reachable.refl _
      · intro v hv; rw [Set.mem_singleton_iff.mp hv]
      · intro r hr v hv
        simp only [branchShell, hr, ↓reduceDIte, Set.mem_singleton_iff] at hv
        rw [hv, htmpl_br i hi t ht r hr]
      · intro r hr
        exact ⟨⟨1 + (i * C + t) * L + r, hbr_mem i hi t ht r hr⟩, by simp [branchShell, hr]⟩
      · intro r hr v hv
        simp only [branchShell, hr, ↓reduceDIte, Set.mem_singleton_iff] at hv
        subst hv
        cases r with
        | zero =>
          refine ⟨root, rfl, ?_, Or.inl ((hmem_edge_iff 0 _).mpr ⟨i, hi, t, ht, 0, hr, rfl, rfl⟩)⟩
          intro hEq; dsimp [root] at hEq; omega
        | succ r' =>
          refine ⟨⟨1 + (i * C + t) * L + r', hbr_mem i hi t ht r' (by omega)⟩,
            by simp [branchShell, show r' < (x.words[i]'hi).length by omega], ?_,
            Or.inl ((hmem_edge_iff _ _).mpr ⟨i, hi, t, ht, r' + 1, hr, rfl, by simp⟩)⟩
          intro hEq; dsimp at hEq; omega
      · intro r hr v hv u hadj
        simp only [branchShell, hr, ↓reduceDIte, Set.mem_singleton_iff] at hv
        subst hv
        have hLi : (x.words[i]'hi).length ≤ L := length_le_flatten (List.getElem_mem hi)
        rcases hadj.2 with hvu | huv
        · rcases (hmem_edge_iff _ u.1).mp hvu with ⟨i', hi', t', ht', r', hr', huEq, hvEq⟩
          have hLi' : (x.words[i']'hi').length ≤ L := length_le_flatten (List.getElem_mem hi')
          by_cases hr'0 : r' = 0
          · simp only [hr'0, ↓reduceIte] at hvEq; dsimp at hvEq; omega
          · simp only [hr'0, ↓reduceIte] at hvEq; dsimp at hvEq
            have hEq' : 1 + (i * C + t) * L + r = 1 + (i' * C + t') * L + (r' - 1) := by omega
            have ⟨hiEq, htEq, hrEq⟩ :=
              branch_id_inj ht ht' (by omega) (by omega) hEq'
            subst hiEq; subst htEq
            have hr'Eq : r' = r + 1 := by omega
            subst hr'Eq
            right; right
            refine ⟨hr', ?_⟩
            simp only [branchShell, hr', ↓reduceDIte, Set.mem_singleton_iff]
            exact Subtype.ext huEq
        · rcases (hmem_edge_iff u.1 _).mp huv with ⟨i', hi', t', ht', r', hr', hvEq, huEq⟩
          have hLi' : (x.words[i']'hi').length ≤ L := length_le_flatten (List.getElem_mem hi')
          have ⟨hiEq, htEq, hrEq⟩ :=
            branch_id_inj ht ht' (by omega) (by omega) hvEq
          subst hiEq; subst htEq; subst hrEq
          left
          cases r with
          | zero =>
            simp only [↓reduceIte] at huEq
            exact Subtype.ext huEq
          | succ r' =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at huEq
            simp only [branchShell, show r' < (x.words[i]'hi).length by omega, ↓reduceDIte,
              Set.mem_singleton_iff]
            exact Subtype.ext (by dsimp; omega)
    constructor
    · rintro ⟨_, hflood⟩
      refine ⟨hwords_valid, ?_⟩
      obtain ⟨F, hF_const, hF_len⟩ := canFloodInLe_iff.mp hflood
      rw [isFloodingSeq_iff] at hF_const
      set raw := rootFloodColors G.induced inst.template F root
      refine ⟨raw.filter fun c ↦ decide (c < 3), ?_, ?_, ?_⟩
      · exact (List.length_filter_le _ _).trans
          ((length_rootFloodColors_le G.induced inst.template F root).trans hF_len)
      · intro c hc
        exact of_decide_eq_true (List.mem_filter.mp hc).2
      · intro w hw
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
        -- By pigeonhole over `C = x.bound + 1` copies, some copy `t < C` receives no pivot.
        have hex_copy : ∃ (t : ℕ) (ht : t < C), ∀ m ∈ F, ∀ r < (x.words[i]'hi).length,
            m.pivot ∉ branchShell i hi t ht (r + 1) := by
          classical
          let hit : Finset ℕ := (Finset.range C).filter fun t ↦
            ∃ ht : t < C, ∃ m ∈ F, ∃ r < (x.words[i]'hi).length,
              m.pivot ∈ branchShell i hi t ht (r + 1)
          have hhit_le : hit.card ≤ F.length := by
            let pick : ℕ → ℕ := fun t ↦
              if h : ∃ ht : t < C, ∃ m ∈ F, ∃ r < (x.words[i]'hi).length,
                  m.pivot ∈ branchShell i hi t ht (r + 1) then
                F.idxOf h.choose_spec.choose
              else 0
            have hmaps : Set.MapsTo pick hit (Finset.range F.length) := by
              intro t ht
              have h := (Finset.mem_filter.mp ht).2
              simp only [pick, h, ↓reduceDIte, Finset.mem_coe, Finset.mem_range]
              exact List.idxOf_lt_length_iff.mpr h.choose_spec.choose_spec.1
            have hinj : Set.InjOn pick hit := by
              intro t₁ ht₁ t₂ ht₂ hEq
              have h1 := (Finset.mem_filter.mp ht₁).2
              have h2 := (Finset.mem_filter.mp ht₂).2
              simp only [pick, h1, h2, ↓reduceDIte] at hEq
              have hm1 := h1.choose_spec.choose_spec
              have hm2 := h2.choose_spec.choose_spec
              have hidx1 : F.idxOf h1.choose_spec.choose < F.length :=
                List.idxOf_lt_length_iff.mpr hm1.1
              have hidx2 : F.idxOf h2.choose_spec.choose < F.length :=
                List.idxOf_lt_length_iff.mpr hm2.1
              have hmEq : h1.choose_spec.choose = h2.choose_spec.choose := by
                have hopt : F[F.idxOf h1.choose_spec.choose]? =
                    F[F.idxOf h2.choose_spec.choose]? := congrArg (fun k ↦ F[k]?) hEq
                rw [List.getElem?_eq_getElem hidx1, List.getElem?_eq_getElem hidx2,
                  List.getElem_idxOf hidx1, List.getElem_idxOf hidx2] at hopt
                exact Option.some.inj hopt
              obtain ⟨r₁, hr₁, hmem₁⟩ := hm1.2
              obtain ⟨r₂, hr₂, hmem₂⟩ := hm2.2
              simp only [branchShell, hr₁, hr₂, ↓reduceDIte, Set.mem_singleton_iff] at hmem₁ hmem₂
              rw [hmEq, hmem₂] at hmem₁
              have hvalEq := congrArg Subtype.val hmem₁
              dsimp only at hvalEq
              have hLi : (x.words[i]'hi).length ≤ L := length_le_flatten (List.getElem_mem hi)
              exact (branch_id_inj h2.choose h1.choose (by omega) (by omega) hvalEq).2.1.symm
            have hle := Finset.card_le_card_of_injOn pick hmaps hinj
            simpa [Finset.card_range] using hle
          have hlt_card : hit.card < (Finset.range C).card := by
            rw [Finset.card_range]; omega
          have hss : hit ⊂ Finset.range C := Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.filter_subset _ _, fun hEq ↦ by
              rw [hEq] at hlt_card; exact lt_irrefl _ hlt_card⟩
          obtain ⟨t, htR, htnot⟩ := Finset.exists_of_ssubset hss
          have ht : t < C := Finset.mem_range.mp htR
          refine ⟨t, ht, fun m hm r hr hmem ↦ htnot ?_⟩
          exact Finset.mem_filter.mpr ⟨htR, ht, m, hm, r, hr, hmem⟩
        obtain ⟨t, ht, hnopiv⟩ := hex_copy
        obtain ⟨hS0_a, hS0_c, hS0_col, hSr_col, hSr_ne, hSr_c, hSr_adj⟩ := hshell_ok i hi t ht
        have hvalid_i := (isValidNoRepeatThreeWord_iff _).mp (hwords_valid _ (List.getElem_mem hi))
        have hsub_raw : (x.words[i]'hi).Sublist raw :=
          shell_subseq_of_flooding G.induced inst.template root (x.words[i]'hi)
            (branchShell i hi t ht) hS0_a hS0_c hS0_col hSr_col hSr_ne hSr_c hSr_adj
            (fun h0 ↦ by rw [htmpl_root]; exact hvalid_i.2.2 h0)
            hvalid_i.2.1 F hF_const hnopiv
        have hfilt_self : (x.words[i]'hi).filter (fun c ↦ decide (c < 3)) = x.words[i]'hi :=
          List.filter_eq_self.mpr fun c hc ↦ decide_eq_true (hvalid_i.1 c hc)
        rw [← hfilt_self]
        exact hsub_raw.filter _
    · rintro ⟨_, seq, hseq_len, _, hseq_sub⟩
      refine ⟨⟨htree, h3col⟩, canFloodInLe_iff.mpr ?_⟩
      refine ⟨seq.map (FloodMove.mk root), ?_, by simpa using hseq_len⟩
      rw [isFloodingSeq_iff, isConstantPainting_iff]
      have hall_cc : ∀ v : {w // w ∈ G.vertices},
          v ∈ colorComponent G.induced
            (totalPainting (applyFloodSeq G.induced inst.template (seq.map (FloodMove.mk root))))
            root := by
        intro v
        rcases (hmem_vtx_iff v.1).mp v.2 with h0 | ⟨i, hi, t, ht, r, hr, hEq⟩
        · have hv : v = root := Subtype.ext h0
          rw [hv]
          exact self_mem_colorComponent _ _ _
        · have hv : v = ⟨1 + (i * C + t) * L + r, hbr_mem i hi t ht r hr⟩ := Subtype.ext hEq
          rw [hv]
          obtain ⟨hS0_a, hS0_c, hS0_col, hSr_col, _, hSr_c, _⟩ := hshell_ok i hi t ht
          exact flooding_of_common_superseq G.induced inst.template root (x.words[i]'hi) seq
            (branchShell i hi t ht) hS0_a hS0_c hS0_col hSr_col hSr_c
            (hseq_sub _ (List.getElem_mem hi)) (r + 1) hr _ (by simp [branchShell, hr])
      intro u v
      have hu := painting_eq_of_mem_colorComponent (hall_cc u)
      have hv := painting_eq_of_mem_colorComponent (hall_cc v)
      exact (Option.some.inj hu).trans (Option.some.inj hv).symm
  · have hval_f : isValidNoRepeatThreeSCS x = false := Bool.eq_false_iff.mpr hval
    simp only [hval_f, Bool.not_false, ↓reduceIte]
    rw [mem_miniaturePaintingLang_iff, mem_noRepeatThreeSCSLang_iff]
    constructor
    · rintro ⟨_, hpaint⟩
      exact (not_canPaintInLe_zero _ _ hpaint).elim
    · rintro ⟨hvalid, _⟩
      have htrue : isValidNoRepeatThreeSCS x = true :=
        (isValidNoRepeatThreeSCS_eq_true_iff x).mpr hvalid
      rw [htrue] at hval_f; cases hval_f

/-- **Corollary 7 (trees, 3 colors)**: **Miniature Painting** restricted to trees with at most `3`
template colors is `NP`-complete. -/
theorem npComplete_miniaturePainting_trees_threeColors :
    NPComplete encPaintingDecisionInstance
      (MiniaturePaintingLang (fun inst ↦ inst.graph.induced.IsTree ∧ AtMostThreeColors inst)) := by
  refine ⟨miniaturePainting_tree_threeColors_mem_NP, ?_⟩
  exact noRepeatThreeSCS_npHard.trans
    ⟨scsToTreePainting, computableInPolyTime_scsToTreePainting,
      fun x ↦ (mem_scsToTreePainting_iff x).symm⟩

end TreeHardness

end Papers.arxiv_2602_00690
