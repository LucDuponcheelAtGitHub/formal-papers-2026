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

public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2602_00690.HardnessCommon

import CslibFrontier.Computability.Complexity.Problems.VertexCover
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Papers.arxiv_2602_00690.Equivalence

/-!
# `NP`-Completeness of Miniature Painting on Split Graphs (`arXiv:2602.00690v1`, Corollary 7)

This module proves unconditionally under standard Lean axioms that **Miniature Painting** restricted
to split graphs (`SimpleGraph.IsSplit`) is `NP`-complete:

1. **`NP` membership (`miniaturePainting_split_mem_NP`)**: certifies the clique `K` of a split
   partition alongside the painting plan via `miniaturePainting_mem_NP_of_npPred`.
2. **`NP`-hardness (`npComplete_miniaturePainting_split`)**: reduces from
   `Cslib.Complexity.VertexCover` (`VertexCover_npComplete`). Given a graph `H = (U, E)` with
   `|U| = n > 0` and target `k ≤ n`, construct a split graph with clique `K = {0, ..., n - 1}`
   (vertex `i` colored `i`) and independent set `I = {n + i * n + j | (i, j) ∈ E}` (vertex
   `n + i * n + j` colored `i` with unique neighbor `j ∈ K`), and target budget `n + k`. A painting
   plan of length `≤ n + k` exists if and only if `H` has a vertex cover of size `≤ k`.

## Main results

* `miniaturePainting_split_mem_NP`: split-graph Miniature Painting lies in `NP`.
* `npComplete_miniaturePainting_split`: split-graph Miniature Painting is `NP`-complete.
-/

public section

namespace Papers.arxiv_2602_00690

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM

/-! ### `NP` membership for split graphs -/

section SplitNP

/-- Bit-mask verifier for `SimpleGraph.IsSplit`: `w[i]` marks membership in the clique `K`. -/
private def checkSplitPred (p : PaintingInstance × List Bool) : Bool :=
  let G := p.1.graph
  let V := G.distinctVertices
  let idx := List.range V.length
  idx.all fun i ↦
    idx.all fun j ↦
      decide (i = j) ||
        let ki := p.2.getD i false
        let kj := p.2.getD j false
        let adj := G.adjBool (V.getD i 0) (V.getD j 0)
        ((!ki || !kj) || adj) && ((ki || kj) || !adj)

private theorem computableInPolyTime_checkSplitPred :
    ComputableInPolyTime checkSplitPred (encPair encPaintingInstance encBits) encBool := by
  unfold checkSplitPred
  have hG0 : ComputableInPolyTime (fun p : PaintingInstance × List Bool ↦ p.1.graph)
      (encPair encPaintingInstance encBits) encGraph :=
    encPaintingInstance_graph_polyTime (ComputableInPolyTime.fst encPaintingInstance encBits)
  have hV0 : ComputableInPolyTime
      (fun p : PaintingInstance × List Bool ↦ p.1.graph.distinctVertices)
      (encPair encPaintingInstance encBits) (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hG0
  have hidx0 : ComputableInPolyTime
      (fun p : PaintingInstance × List Bool ↦ List.range p.1.graph.distinctVertices.length)
      (encPair encPaintingInstance encBits) (encList encUnary) :=
    ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encNat).comp hV0)
  have hidx1 : ComputableInPolyTime
      (fun q : (PaintingInstance × List Bool) × ℕ ↦ List.range q.1.1.graph.distinctVertices.length)
      (encPair (encPair encPaintingInstance encBits) encUnary) (encList encUnary) :=
    hidx0.comp (ComputableInPolyTime.fst _ _)
  refine ComputableInPolyTime.allWithInput hidx0 (ComputableInPolyTime.allWithInput hidx1 ?_)
  set enc := encPair (encPair (encPair encPaintingInstance encBits) encUnary) encUnary
  have hi : ComputableInPolyTime
      (fun r : ((PaintingInstance × List Bool) × ℕ) × ℕ ↦ r.1.2) enc encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hj : ComputableInPolyTime
      (fun r : ((PaintingInstance × List Bool) × ℕ) × ℕ ↦ r.2) enc encUnary :=
    ComputableInPolyTime.snd _ _
  have hw : ComputableInPolyTime
      (fun r : ((PaintingInstance × List Bool) × ℕ) × ℕ ↦ r.1.1.2) enc encBits :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hG : ComputableInPolyTime
      (fun r : ((PaintingInstance × List Bool) × ℕ) × ℕ ↦ r.1.1.1.graph) enc encGraph :=
    hG0.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hV : ComputableInPolyTime
      (fun r : ((PaintingInstance × List Bool) × ℕ) × ℕ ↦ r.1.1.1.graph.distinctVertices)
      enc (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hG
  have hki := ComputableInPolyTime.bitsGetDWithInput hw hi false
  have hkj := ComputableInPolyTime.bitsGetDWithInput hw hj false
  have hvi := ComputableInPolyTime.listGetDWithInput hV hi 0
  have hvj := ComputableInPolyTime.listGetDWithInput hV hj 0
  have hadj : ComputableInPolyTime
      (fun r : ((PaintingInstance × List Bool) × ℕ) × ℕ ↦
        r.1.1.1.graph.adjBool (r.1.1.1.graph.distinctVertices.getD r.1.2 0)
          (r.1.1.1.graph.distinctVertices.getD r.2 0)) enc encBool :=
    Graph.computableInPolyTime_adjBool_comp hG hvi hvj
  have h1 := ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_not.comp hki)
      (ComputableInPolyTime.bool_not.comp hkj)) hadj
  have h2 := ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.bool_or' hki hkj) (ComputableInPolyTime.bool_not.comp hadj)
  exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.unary_eq' hi hj)
    (ComputableInPolyTime.bool_and' h1 h2)

/-- **NP membership for split graphs**. -/
theorem miniaturePainting_split_mem_NP :
    MiniaturePaintingLang (fun inst ↦ inst.graph.induced.IsSplit) ∈
      Cslib.Complexity.NP encPaintingDecisionInstance := by
  refine miniaturePainting_mem_NP_of_npPred Polynomial.X checkSplitPred
    computableInPolyTime_checkSplitPred ?_ ?_
  · intro inst w hw
    unfold checkSplitPred at hw
    dsimp only at hw
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
      Bool.and_eq_true, Bool.not_eq_true'] at hw
    set V := inst.graph.distinctVertices
    let K : Set {v // v ∈ inst.graph.vertices} :=
      {v | w.getD (V.idxOf v.1) false = true}
    rw [SimpleGraph.isSplit_iff_exists_isClique_isIndepSet_compl]
    refine ⟨K, ?_, ?_⟩
    · intro u hu v hv huv
      have hi : V.idxOf u.1 < V.length :=
        List.idxOf_lt_length_iff.mpr (inst.graph.mem_distinctVertices.mpr u.2)
      have hj : V.idxOf v.1 < V.length :=
        List.idxOf_lt_length_iff.mpr (inst.graph.mem_distinctVertices.mpr v.2)
      have hij : V.idxOf u.1 ≠ V.idxOf v.1 := by
        intro hEq
        have := congrArg (V.getD · 0) hEq
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at this
        simp only [Option.getD_some, List.getElem_idxOf hi, List.getElem_idxOf hj] at this
        exact huv (Subtype.ext this)
      have hchk := hw (V.idxOf u.1) hi (V.idxOf v.1) hj
      rcases hchk with hEq | ⟨h1, _⟩
      · exact (hij hEq).elim
      · have hhu : w.getD (V.idxOf u.1) false = true := hu
        have hhv : w.getD (V.idxOf v.1) false = true := hv
        rcases h1 with (hnu | hnv) | hadj
        · exact Bool.noConfusion (hhu.symm.trans hnu)
        · exact Bool.noConfusion (hhv.symm.trans hnv)
        · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at hadj
          simp only [Option.getD_some, List.getElem_idxOf hi, List.getElem_idxOf hj] at hadj
          exact (inst.graph.adjBool_eq_true_iff u.1 v.1).mp hadj
    · intro u hu v hv huv hadj
      have hu' : w.getD (V.idxOf u.1) false = false := Bool.eq_false_iff.mpr hu
      have hv' : w.getD (V.idxOf v.1) false = false := Bool.eq_false_iff.mpr hv
      have hi : V.idxOf u.1 < V.length :=
        List.idxOf_lt_length_iff.mpr (inst.graph.mem_distinctVertices.mpr u.2)
      have hj : V.idxOf v.1 < V.length :=
        List.idxOf_lt_length_iff.mpr (inst.graph.mem_distinctVertices.mpr v.2)
      have hij : V.idxOf u.1 ≠ V.idxOf v.1 := by
        intro hEq
        have := congrArg (V.getD · 0) hEq
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at this
        simp only [Option.getD_some, List.getElem_idxOf hi, List.getElem_idxOf hj] at this
        exact huv (Subtype.ext this)
      have hchk := hw (V.idxOf u.1) hi (V.idxOf v.1) hj
      rcases hchk with hEq | ⟨_, h2⟩
      · exact (hij hEq).elim
      · rcases h2 with (hku | hkv) | hnotadj
        · exact Bool.noConfusion (hku.symm.trans hu')
        · exact Bool.noConfusion (hkv.symm.trans hv')
        · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at hnotadj
          simp only [Option.getD_some, List.getElem_idxOf hi, List.getElem_idxOf hj] at hnotadj
          have htrue : inst.graph.adjBool u.1 v.1 = true :=
            (inst.graph.adjBool_eq_true_iff u.1 v.1).mpr hadj
          exact Bool.noConfusion (htrue.symm.trans hnotadj)
  · intro inst hsplit
    classical
    obtain ⟨K, hKclq, hKind⟩ :=
      SimpleGraph.isSplit_iff_exists_isClique_isIndepSet_compl.mp hsplit
    set V := inst.graph.distinctVertices
    let w : List Bool := V.pmap
      (fun u hu ↦ decide (⟨u, inst.graph.mem_distinctVertices.mp hu⟩ ∈ K)) (fun _ h ↦ h)
    have hw_len : w.length = V.length := by simp [w]
    refine ⟨w, by simp [hw_len], fun k ↦ ?_⟩
    unfold checkSplitPred
    dsimp only
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
      Bool.and_eq_true, Bool.not_eq_true']
    intro i hi j hj
    by_cases hij : i = j
    · exact Or.inl hij
    · right
      have hget : ∀ r (hr : r < V.length),
          (w ++ List.replicate k false).getD r false =
            decide (⟨V[r], inst.graph.mem_distinctVertices.mp (List.getElem_mem hr)⟩ ∈ K) := by
        intro r hr
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
          List.getElem?_eq_getElem (by omega)]
        simp [w]
      have hgetV : ∀ r (hr : r < V.length), V.getD r 0 = V[r] := by
        intro r hr
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]; rfl
      rw [hget i hi, hget j hj, hgetV i hi, hgetV j hj]
      set ui : {v // v ∈ inst.graph.vertices} :=
        ⟨V[i], inst.graph.mem_distinctVertices.mp (List.getElem_mem hi)⟩
      set uj : {v // v ∈ inst.graph.vertices} :=
        ⟨V[j], inst.graph.mem_distinctVertices.mp (List.getElem_mem hj)⟩
      have huij : ui ≠ uj := by
        intro hEq
        have hval : V[i] = V[j] := congrArg Subtype.val hEq
        have := List.nodup_iff_injective_getElem.mp inst.graph.nodup_distinctVertices
          (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hval
        exact hij (by simpa using this)
      by_cases hui : ui ∈ K <;> by_cases huj : uj ∈ K
      · have hadj : inst.graph.adjBool V[i] V[j] = true :=
          (inst.graph.adjBool_eq_true_iff V[i] V[j]).mpr (hKclq hui huj huij)
        simp [hui, huj, hadj]
      · simp [hui, huj]
      · simp [hui, huj]
      · have hnotadj : inst.graph.adjBool V[i] V[j] = false := by
          rw [Bool.eq_false_iff]
          intro htrue
          exact hKind hui huj huij ((inst.graph.adjBool_eq_true_iff V[i] V[j]).mp htrue)
        simp [hui, huj, hnotadj]

end SplitNP

/-! ### Reduction from `VertexCover` to split-graph `MiniaturePaintingLang` -/

section SplitHardness

/-- Trivial YES split-graph decision instance (`K₁` with budget `1`). -/
private def trivialYesSplit : PaintingDecisionInstance :=
  ⟨⟨⟨[0], []⟩, [0]⟩, 1⟩

/-- Trivial NO split-graph decision instance (`K₁` with budget `0`). -/
private def trivialNoSplit : PaintingDecisionInstance :=
  ⟨⟨⟨[0], []⟩, [0]⟩, 0⟩

/-- Directed adjacency index pairs `(i, j)` of `H.distinctVertices`. -/
private def vcAdjPairs (H : Graph) : List (ℕ × ℕ) :=
  let V := H.distinctVertices
  let n := V.length
  (List.range n).flatMap fun i ↦
    ((List.range n).filter fun j ↦ H.adjBool (V.getD i 0) (V.getD j 0)).map fun j ↦ (i, j)

/-- Split graph + template + budget constructed from a non-degenerate `VertexCoverInstance`. -/
private def buildSplitPainting (x : VertexCoverInstance) : PaintingDecisionInstance :=
  let V := x.graph.distinctVertices
  let n := V.length
  let pairs := vcAdjPairs x.graph
  let cliqueVerts : List ℕ := List.range n
  let indepVerts : List ℕ := pairs.map fun p ↦ n + p.1 * n + p.2
  let cliqueEdges : List (ℕ × ℕ) :=
    (List.range n).flatMap fun i ↦
      ((List.range n).filter fun j ↦ !decide (i = j)).map fun j ↦ (i, j)
  let pendantEdges : List (ℕ × ℕ) := pairs.map fun p ↦ (p.2, n + p.1 * n + p.2)
  let colors : List ℕ := List.range n ++ pairs.map Prod.fst
  ⟨⟨⟨cliqueVerts ++ indepVerts, cliqueEdges ++ pendantEdges⟩, colors⟩, n + x.k⟩

/-- Polynomial-time reduction from `VertexCover` to split-graph **Miniature Painting**. -/
private def vertexCoverToSplitPainting (x : VertexCoverInstance) : PaintingDecisionInstance :=
  let n := x.graph.distinctVertices.length
  if decide (n = 0) then
    if decide (x.k = 0) then trivialYesSplit else trivialNoSplit
  else if decide (x.k ≤ n) then
    buildSplitPainting x
  else
    trivialNoSplit

private theorem computableInPolyTime_vcAdjPairs :
    ComputableInPolyTime vcAdjPairs encGraph (encList (encPair encUnary encUnary)) := by
  unfold vcAdjPairs
  have hV0 := Graph.computableInPolyTime_distinctVertices
  have hn0 : ComputableInPolyTime (fun H : Graph ↦ H.distinctVertices.length) encGraph encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hV0
  have hr0 : ComputableInPolyTime (fun H : Graph ↦ List.range H.distinctVertices.length)
      encGraph (encList encUnary) := ComputableInPolyTime.range.comp hn0
  refine ComputableInPolyTime.flatMapWithInput hr0 ?_
  set e1 := encPair encGraph encUnary
  have hG1 : ComputableInPolyTime (fun p : Graph × ℕ ↦ p.1) e1 encGraph :=
    ComputableInPolyTime.fst _ _
  have hi1 : ComputableInPolyTime (fun p : Graph × ℕ ↦ p.2) e1 encUnary :=
    ComputableInPolyTime.snd _ _
  have hr1 : ComputableInPolyTime (fun p : Graph × ℕ ↦ List.range p.1.distinctVertices.length)
      e1 (encList encUnary) := hr0.comp hG1
  have hfilt : ComputableInPolyTime
      (fun p : Graph × ℕ ↦
        (List.range p.1.distinctVertices.length).filter fun j ↦
          p.1.adjBool (p.1.distinctVertices.getD p.2 0) (p.1.distinctVertices.getD j 0))
      e1 (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput hr1 ?_
    set e2 := encPair e1 encUnary
    have hG2 := hG1.comp (ComputableInPolyTime.fst e1 encUnary)
    have hV2 := hV0.comp hG2
    have hi2 := hi1.comp (ComputableInPolyTime.fst e1 encUnary)
    have hj2 : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.2) e2 encUnary :=
      ComputableInPolyTime.snd _ _
    have hvi := ComputableInPolyTime.listGetDWithInput hV2 hi2 0
    have hvj := ComputableInPolyTime.listGetDWithInput hV2 hj2 0
    exact Graph.computableInPolyTime_adjBool_comp hG2 hvi hvj
  refine ComputableInPolyTime.mapWithInput hfilt ?_
  have hi2 := hi1.comp (ComputableInPolyTime.fst e1 encUnary)
  have hj2 : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.2) (encPair e1 encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  exact ComputableInPolyTime.pair (enc := encPair encUnary encUnary) hi2 hj2

private theorem computableInPolyTime_buildSplitPainting :
    ComputableInPolyTime buildSplitPainting encVertexCoverInstance encPaintingDecisionInstance := by
  unfold buildSplitPainting
  have hG : ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.graph)
      encVertexCoverInstance encGraph :=
    encVertexCoverInstance_graph_polyTime ComputableInPolyTime.id'
  have hk : ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.k)
      encVertexCoverInstance encNat :=
    encVertexCoverInstance_k_polyTime ComputableInPolyTime.id'
  have hn : ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.graph.distinctVertices.length)
      encVertexCoverInstance encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hr : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ List.range x.graph.distinctVertices.length)
      encVertexCoverInstance (encList encUnary) := ComputableInPolyTime.range.comp hn
  have hpairs : ComputableInPolyTime (fun x : VertexCoverInstance ↦ vcAdjPairs x.graph)
      encVertexCoverInstance (encList (encPair encUnary encUnary)) :=
    computableInPolyTime_vcAdjPairs.comp hG
  have hclqV : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ List.range x.graph.distinctVertices.length)
      encVertexCoverInstance (encList encNat) := by
    have hmap : ComputableInPolyTime
        (fun x : VertexCoverInstance ↦
          (List.range x.graph.distinctVertices.length).map fun i ↦ i)
        encVertexCoverInstance (encList encNat) :=
      ComputableInPolyTime.mapWithInput hr
        (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.snd encVertexCoverInstance encUnary))
    simpa [List.map_id'] using hmap
  have hindV : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        (vcAdjPairs x.graph).map fun p ↦
          x.graph.distinctVertices.length + p.1 * x.graph.distinctVertices.length + p.2)
      encVertexCoverInstance (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput hpairs ?_
    set e := encPair encVertexCoverInstance (encPair encUnary encUnary)
    have hn1 :=
      hn.comp (ComputableInPolyTime.fst encVertexCoverInstance (encPair encUnary encUnary))
    have hp1 : ComputableInPolyTime (fun q : VertexCoverInstance × (ℕ × ℕ) ↦ q.2.1) e encUnary :=
      (ComputableInPolyTime.fst encUnary encUnary).comp (ComputableInPolyTime.snd _ _)
    have hp2 : ComputableInPolyTime (fun q : VertexCoverInstance × (ℕ × ℕ) ↦ q.2.2) e encUnary :=
      (ComputableInPolyTime.snd encUnary encUnary).comp (ComputableInPolyTime.snd _ _)
    exact ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' hn1 (ComputableInPolyTime.unary_mul' hp1 hn1)) hp2)
  have hverts := ComputableInPolyTime.listAppend' hclqV hindV
  have hclqE : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        (List.range x.graph.distinctVertices.length).flatMap fun i ↦
          ((List.range x.graph.distinctVertices.length).filter fun j ↦ !decide (i = j)).map
            fun j ↦ (i, j))
      encVertexCoverInstance (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hr ?_
    set e1 := encPair encVertexCoverInstance encUnary
    have hr1 := hr.comp (ComputableInPolyTime.fst encVertexCoverInstance encUnary)
    have hi1 : ComputableInPolyTime (fun p : VertexCoverInstance × ℕ ↦ p.2) e1 encUnary :=
      ComputableInPolyTime.snd _ _
    have hfilt : ComputableInPolyTime
        (fun p : VertexCoverInstance × ℕ ↦
          (List.range p.1.graph.distinctVertices.length).filter fun j ↦ !decide (p.2 = j))
        e1 (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput hr1 ?_
      have hi2 := hi1.comp (ComputableInPolyTime.fst e1 encUnary)
      have hj2 : ComputableInPolyTime (fun q : (VertexCoverInstance × ℕ) × ℕ ↦ q.2)
          (encPair e1 encUnary) encUnary := ComputableInPolyTime.snd _ _
      exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.unary_eq' hi2 hj2)
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have hi2 := ComputableInPolyTime.unary_to_binary.comp
      (hi1.comp (ComputableInPolyTime.fst e1 encUnary))
    have hj2 := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.snd e1 encUnary)
    exact ComputableInPolyTime.pair (enc := encPair encNat encNat) hi2 hj2
  have hpendE : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        (vcAdjPairs x.graph).map fun p ↦
          (p.2, x.graph.distinctVertices.length + p.1 * x.graph.distinctVertices.length + p.2))
      encVertexCoverInstance (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.mapWithInput hpairs ?_
    set e := encPair encVertexCoverInstance (encPair encUnary encUnary)
    have hn1 :=
      hn.comp (ComputableInPolyTime.fst encVertexCoverInstance (encPair encUnary encUnary))
    have hp1 : ComputableInPolyTime (fun q : VertexCoverInstance × (ℕ × ℕ) ↦ q.2.1) e encUnary :=
      (ComputableInPolyTime.fst encUnary encUnary).comp (ComputableInPolyTime.snd _ _)
    have hp2 : ComputableInPolyTime (fun q : VertexCoverInstance × (ℕ × ℕ) ↦ q.2.2) e encUnary :=
      (ComputableInPolyTime.snd encUnary encUnary).comp (ComputableInPolyTime.snd _ _)
    exact ComputableInPolyTime.pair (enc := encPair encNat encNat)
      (ComputableInPolyTime.unary_to_binary.comp hp2)
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' hn1 (ComputableInPolyTime.unary_mul' hp1 hn1)) hp2))
  have hedges := ComputableInPolyTime.listAppend' hclqE hpendE
  have hgraph : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ (buildSplitPainting x).inst.graph)
      encVertexCoverInstance encGraph :=
    encGraph_mk_polyTime hverts hedges
  have hpairs_fst : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ (vcAdjPairs x.graph).map Prod.fst)
      encVertexCoverInstance (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput hpairs ?_
    exact ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.fst encUnary encUnary).comp
        (ComputableInPolyTime.snd encVertexCoverInstance (encPair encUnary encUnary)))
  have hcols := ComputableInPolyTime.listAppend' hclqV hpairs_fst
  have hinst := encPaintingInstance_mk_polyTime hgraph hcols
  have hbound := ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.unary_to_binary.comp hn) hk
  exact encPaintingDecisionInstance_mk_polyTime hinst hbound

private theorem computableInPolyTime_vertexCoverToSplitPainting :
    ComputableInPolyTime vertexCoverToSplitPainting
      encVertexCoverInstance encPaintingDecisionInstance := by
  unfold vertexCoverToSplitPainting
  have hG := encVertexCoverInstance_graph_polyTime ComputableInPolyTime.id'
  have hk := encVertexCoverInstance_k_polyTime ComputableInPolyTime.id'
  have hn : ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.graph.distinctVertices.length)
      encVertexCoverInstance encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hn0 := ComputableInPolyTime.unary_eq' hn (ComputableInPolyTime.const 0)
  have hk0 := ComputableInPolyTime.decide_eq' hk (ComputableInPolyTime.const 0)
  have hkn := ComputableInPolyTime.binary_le' hk (ComputableInPolyTime.unary_to_binary.comp hn)
  exact ComputableInPolyTime.ite' hn0
    (ComputableInPolyTime.ite' hk0
      (ComputableInPolyTime.const trivialYesSplit)
      (ComputableInPolyTime.const trivialNoSplit))
    (ComputableInPolyTime.ite' hkn
      computableInPolyTime_buildSplitPainting
      (ComputableInPolyTime.const trivialNoSplit))

private theorem mem_vcAdjPairs_iff (H : Graph) (p : ℕ × ℕ) :
    p ∈ vcAdjPairs H ↔
      ∃ (hi : p.1 < H.distinctVertices.length) (hj : p.2 < H.distinctVertices.length),
        H.toSimpleGraph.Adj H.distinctVertices[p.1] H.distinctVertices[p.2] := by
  unfold vcAdjPairs
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨i, hi, j, ⟨hj, hadj⟩, hEq⟩
    have hp1 : i = p.1 := (Prod.mk.inj hEq).1
    have hp2 : j = p.2 := (Prod.mk.inj hEq).2
    subst hp1; subst hp2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at hadj
    simp only [Option.getD_some] at hadj
    exact ⟨hi, hj, (H.adjBool_eq_true_iff _ _).mp hadj⟩
  · rintro ⟨hi, hj, hadj⟩
    refine ⟨p.1, hi, p.2, ⟨hj, ?_⟩, Prod.eta p⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    simp only [Option.getD_some]
    exact (H.adjBool_eq_true_iff _ _).mpr hadj

private theorem nodup_vcAdjPairs (H : Graph) : (vcAdjPairs H).Nodup := by
  unfold vcAdjPairs
  rw [List.nodup_flatMap]
  refine ⟨fun i _ ↦ (List.nodup_range.filter _).map fun a b h ↦ (Prod.mk.inj h).2, ?_⟩
  exact List.nodup_range.pairwise_of_forall_ne fun i _ j _ hij x hx1 hx2 ↦ by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx1
    obtain ⟨_, _, hEq⟩ := List.mem_map.mp hx2
    exact hij (Prod.mk.inj hEq).1.symm

private theorem isSplit_trivial (b : ℕ) :
    (⟨⟨⟨[0], []⟩, [0]⟩, b⟩ : PaintingDecisionInstance).inst.graph.induced.IsSplit := by
  rw [SimpleGraph.isSplit_iff_exists_isClique_isIndepSet_compl]
  refine ⟨Set.univ, fun u _ v _ huv ↦ ?_, fun u hu ↦ (hu trivial).elim⟩
  have hu0 : u.1 = 0 := by simpa using u.2
  have hv0 : v.1 = 0 := by simpa using v.2
  exact (huv (Subtype.ext (hu0.trans hv0.symm))).elim

/-- Structural properties of `buildSplitPainting x`: `IsSplit`, exact template colors, and exact
adjacency characterization. -/
private theorem buildSplitPainting_isSplit (x : VertexCoverInstance) :
    (buildSplitPainting x).inst.graph.induced.IsSplit := by
  set n := x.graph.distinctVertices.length
  set G := (buildSplitPainting x).inst.graph
  rw [SimpleGraph.isSplit_iff_exists_isClique_isIndepSet_compl]
  refine ⟨{v | v.1 < n}, ?_, ?_⟩
  · intro u hu v hv huv
    have hune : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
    have hmemE : (u.1, v.1) ∈ G.edges := by
      refine List.mem_append_left _ ?_
      rw [List.mem_flatMap]
      refine ⟨u.1, List.mem_range.mpr hu, List.mem_map.mpr ⟨v.1, ?_, rfl⟩⟩
      rw [List.mem_filter]
      exact ⟨List.mem_range.mpr hv, by simp [hune]⟩
    exact ⟨hune, Or.inl hmemE⟩
  · intro u hu v hv _ hadj
    have hu' : n ≤ u.1 := Nat.not_lt.mp hu
    have hv' : n ≤ v.1 := Nat.not_lt.mp hv
    have hlt_edge : ∀ e ∈ G.edges, e.1 < n := by
      intro e he
      rcases List.mem_append.mp he with hclq | hpend
      · obtain ⟨i, hi, hmap⟩ := List.mem_flatMap.mp hclq
        obtain ⟨j, _, hEq⟩ := List.mem_map.mp hmap
        rw [List.mem_range] at hi
        have := (Prod.mk.inj hEq).1
        omega
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hpend
        exact ((mem_vcAdjPairs_iff x.graph p).mp hp).2.1
    rcases hadj.2 with h1 | h2
    · exact absurd (hlt_edge (u.1, v.1) h1) (by omega)
    · exact absurd (hlt_edge (v.1, u.1) h2) (by omega)

/-- Exact correctness of `vertexCoverToSplitPainting`. -/
private theorem mem_miniaturePainting_split_iff (x : VertexCoverInstance) :
    vertexCoverToSplitPainting x ∈
        MiniaturePaintingLang (fun inst ↦ inst.graph.induced.IsSplit) ↔
      x ∈ Cslib.Complexity.VertexCover := by
  set V := x.graph.distinctVertices
  set n := V.length
  have hcardV : x.graph.vertices.toFinset.card = n := by
    have hset : V.toFinset = x.graph.vertices.toFinset := by
      ext u; simp [V, List.mem_toFinset, x.graph.mem_distinctVertices]
    rw [← hset, List.toFinset_card_of_nodup x.graph.nodup_distinctVertices]
  unfold vertexCoverToSplitPainting
  dsimp only
  split_ifs with hn0 hk0 hkn
  · have hn_eq : n = 0 := of_decide_eq_true hn0
    have hk_eq : x.k = 0 := of_decide_eq_true hk0
    rw [mem_miniaturePaintingLang_iff, Cslib.Complexity.mem_VertexCover_iff_exists_card_le,
      hcardV, hn_eq, hk_eq]
    constructor
    · intro _
      refine ⟨le_rfl, ∅, by simp, ?_, by simp⟩
      intro u hu
      have hmem := x.graph.mem_distinctVertices.mpr hu
      have hnil : V = [] := List.eq_nil_of_length_eq_zero hn_eq
      simp [V, hnil] at hmem
    · intro _
      refine ⟨isSplit_trivial 1, ?_⟩
      rw [canPaintInLe_iff]
      refine ⟨[⟨Set.univ, 0⟩], ?_, le_rfl⟩
      rw [isPaintingPlan_iff]
      refine ⟨by simp, ?_, ?_⟩
      · intro σ hσ
        simp only [List.mem_singleton] at hσ
        subst hσ
        rw [isPaintingArea_iff]
        refine ⟨⟨⟨0, by simp [trivialYesSplit]⟩, trivial⟩, fun a b ↦ ?_⟩
        have ha : a.1.1 = 0 := by simpa [trivialYesSplit] using a.1.2
        have hb : b.1.1 = 0 := by simpa [trivialYesSplit] using b.1.2
        have hEq : a = b := Subtype.ext (Subtype.ext (ha.trans hb.symm))
        rw [hEq]
      · funext v
        have hv0 : v.1 = 0 := by simpa [trivialYesSplit] using v.2
        have h0 : trivialYesSplit.inst.graph.distinctVertices.idxOf 0 = 0 := by
          have hnd : trivialYesSplit.inst.graph.vertices.Nodup := by simp [trivialYesSplit]
          rw [distinctVertices_eq_of_nodup _ hnd]
          rfl
        rw [applyPlan_cons, applyPlan_nil, applyStroke_of_mem (Set.mem_univ v),
          totalPainting_apply, PaintingInstance.template_eq_getD, hv0, h0]
        rfl
  · have hn_eq : n = 0 := of_decide_eq_true hn0
    rw [mem_miniaturePaintingLang_iff, Cslib.Complexity.mem_VertexCover_iff_exists_card_le,
      hcardV, hn_eq]
    constructor
    · intro ⟨_, hpaint⟩
      have hne : Nonempty {v // v ∈ trivialNoSplit.inst.graph.vertices} :=
        ⟨⟨0, by simp [trivialNoSplit]⟩⟩
      exact (not_canPaintInLe_zero trivialNoSplit.inst.graph.induced
        trivialNoSplit.inst.template hpaint).elim
    · intro ⟨hle, _⟩
      have hk_ne : x.k ≠ 0 := by simpa using hk0
      omega
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero (by simpa [n, V] using hn0)
    have hkn' : x.k ≤ n := of_decide_eq_true hkn
    rw [mem_miniaturePaintingLang_iff, Cslib.Complexity.mem_VertexCover_iff_exists_card_le, hcardV]
    simp only [buildSplitPainting_isSplit x, true_and, hkn', true_and]
    set inst := (buildSplitPainting x).inst
    set G := inst.graph
    set pairs := vcAdjPairs x.graph
    have hG_verts : G.vertices = List.range n ++ pairs.map fun p ↦ n + p.1 * n + p.2 := rfl
    have hnd_ind : (pairs.map fun p ↦ n + p.1 * n + p.2).Nodup := by
      refine (nodup_vcAdjPairs x.graph).map_on fun p hp q hq hEq ↦ ?_
      have hp2 : p.2 < n := ((mem_vcAdjPairs_iff x.graph p).mp hp).2.1
      have hq2 : q.2 < n := ((mem_vcAdjPairs_iff x.graph q).mp hq).2.1
      have h1 : p.1 * n + p.2 = q.1 * n + q.2 := by omega
      have hp1 : p.1 = q.1 := by
        have hd1 : (p.1 * n + p.2) / n = p.1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt hp2, Nat.add_zero]
        have hd2 : (q.1 * n + q.2) / n = q.1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt hq2, Nat.add_zero]
        rw [← hd1, ← hd2, h1]
      have hp2' : p.2 = q.2 := by nlinarith
      exact Prod.ext hp1 hp2'
    have hnd_V : G.vertices.Nodup := by
      rw [hG_verts]
      refine List.nodup_append.mpr ⟨List.nodup_range, hnd_ind, fun a ha b hb hEq ↦ ?_⟩
      rw [List.mem_range] at ha
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hb
      omega
    have hdist_eq : G.distinctVertices = G.vertices := distinctVertices_eq_of_nodup G hnd_V
    let clq (i : ℕ) (hi : i < n) : {v // v ∈ G.vertices} :=
      ⟨i, List.mem_append_left _ (List.mem_range.mpr hi)⟩
    let pend (p : ℕ × ℕ) (hp : p ∈ pairs) : {v // v ∈ G.vertices} :=
      ⟨n + p.1 * n + p.2, List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)⟩
    have htmpl_clq : ∀ i (hi : i < n), inst.template (clq i hi) = i := by
      intro i hi
      change inst.colors.getD (G.distinctVertices.idxOf i) 0 = i
      rw [hdist_eq]
      have hlt : i < (List.range n ++ pairs.map fun p ↦ n + p.1 * n + p.2).length := by
        rw [List.length_append, List.length_range]; omega
      have hget : (List.range n ++ pairs.map fun p ↦ n + p.1 * n + p.2)[i]'hlt = i := by
        rw [List.getElem_append_left (by simp [hi]), List.getElem_range]
      have hidx : G.vertices.idxOf i = i := by
        have hnd' : (List.range n ++ pairs.map fun p ↦ n + p.1 * n + p.2).Nodup := hnd_V
        rw [hG_verts]
        simpa [hget] using List.Nodup.idxOf_getElem hnd' i hlt
      rw [hidx]
      change (List.range n ++ pairs.map Prod.fst).getD i 0 = i
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hi]),
        List.getElem?_eq_getElem (by simp [hi])]
      simp
    have htmpl_pend : ∀ p (hp : p ∈ pairs), inst.template (pend p hp) = p.1 := by
      intro p hp
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hp
      change inst.colors.getD (G.distinctVertices.idxOf (n + pairs[r].1 * n + pairs[r].2)) 0 =
        pairs[r].1
      rw [hdist_eq]
      have hlt : n + r < (List.range n ++ pairs.map fun q ↦ n + q.1 * n + q.2).length := by
        rw [List.length_append, List.length_range, List.length_map]; omega
      have hget : (List.range n ++ pairs.map fun q ↦ n + q.1 * n + q.2)[n + r]'hlt =
          n + pairs[r].1 * n + pairs[r].2 := by
        rw [List.getElem_append_right (by simp)]
        simp
      have hidx : G.vertices.idxOf (n + pairs[r].1 * n + pairs[r].2) = n + r := by
        have hnd' : (List.range n ++ pairs.map fun q ↦ n + q.1 * n + q.2).Nodup := hnd_V
        rw [hG_verts]
        simpa [hget] using List.Nodup.idxOf_getElem hnd' (n + r) hlt
      rw [hidx]
      change (List.range n ++ pairs.map Prod.fst).getD (n + r) 0 = pairs[r].1
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), List.length_range,
        Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by simp [hr])]
      simp
    have hclq_adj : ∀ (i j : ℕ) (hi : i < n) (hj : j < n), i ≠ j →
        G.induced.Adj (clq i hi) (clq j hj) := by
      intro i j hi hj hij
      refine ⟨hij, Or.inl (List.mem_append_left _ ?_)⟩
      rw [List.mem_flatMap]
      refine ⟨i, List.mem_range.mpr hi, List.mem_map.mpr ⟨j, ?_, rfl⟩⟩
      rw [List.mem_filter]
      exact ⟨List.mem_range.mpr hj, by simp [hij]⟩
    have hG_edges : G.edges =
        ((List.range n).flatMap fun i ↦
          ((List.range n).filter fun j ↦ !decide (i = j)).map fun j ↦ (i, j)) ++
        (pairs.map fun p ↦ (p.2, n + p.1 * n + p.2)) := rfl
    have hpend_adj_iff : ∀ (p : ℕ × ℕ) (hp : p ∈ pairs) (w : {v // v ∈ G.vertices}),
        G.induced.Adj (pend p hp) w ↔ w.1 = p.2 := by
      intro p hp w
      have hp2 : p.2 < n := ((mem_vcAdjPairs_iff x.graph p).mp hp).2.1
      rw [Graph.induced_adj]
      constructor
      · intro hadj
        rcases hadj.2 with h1 | h2
        · rw [hG_edges] at h1
          rcases List.mem_append.mp h1 with hclqE | hpendE
          · obtain ⟨i, hi, hmap⟩ := List.mem_flatMap.mp hclqE
            obtain ⟨j, _, hEq⟩ := List.mem_map.mp hmap
            have hfst := (Prod.mk.inj hEq).1
            dsimp only [pend] at hfst
            rw [List.mem_range] at hi
            omega
          · obtain ⟨q, hq, hEq⟩ := List.mem_map.mp hpendE
            have hq2 : q.2 < n := ((mem_vcAdjPairs_iff x.graph q).mp hq).2.1
            have hfst := (Prod.mk.inj hEq).1
            dsimp only [pend] at hfst
            omega
        · rw [hG_edges] at h2
          rcases List.mem_append.mp h2 with hclqE | hpendE
          · obtain ⟨i, hi, hmap⟩ := List.mem_flatMap.mp hclqE
            obtain ⟨j, hj, hEq⟩ := List.mem_map.mp hmap
            rw [List.mem_filter, List.mem_range] at hj
            have hsnd := (Prod.mk.inj hEq).2
            dsimp only [pend] at hsnd
            omega
          · obtain ⟨q, hq, hEq⟩ := List.mem_map.mp hpendE
            have hq1 : q.2 = w.1 := (Prod.mk.inj hEq).1
            have hq2 : n + q.1 * n + q.2 = n + p.1 * n + p.2 := (Prod.mk.inj hEq).2
            have hp_eq : q = p := by
              have hq_lt : q.2 < n := ((mem_vcAdjPairs_iff x.graph q).mp hq).2.1
              have h1 : q.1 * n + q.2 = p.1 * n + p.2 := by omega
              have hq1' : q.1 = p.1 := by
                have hd1 : (q.1 * n + q.2) / n = q.1 := by
                  rw [Nat.mul_comm, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt hq_lt, Nat.add_zero]
                have hd2 : (p.1 * n + p.2) / n = p.1 := by
                  rw [Nat.mul_comm, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt hp2, Nat.add_zero]
                rw [← hd1, ← hd2, h1]
              exact Prod.ext hq1' (by nlinarith)
            rw [← hq1, hp_eq]
      · intro hw
        refine ⟨by dsimp only [pend]; omega, Or.inr ?_⟩
        rw [hG_edges]
        refine List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, ?_⟩)
        exact Prod.ext hw.symm rfl
    constructor
    · -- Soundness: a painting plan `P` of length `≤ n + x.k` yields a vertex cover of size `≤ x.k`.
      intro hpaint
      rw [canPaintInLe_iff] at hpaint
      obtain ⟨P, hPplan, hPlen⟩ := hpaint
      classical
      let colCount (i : ℕ) : ℕ := (P.filter fun σ ↦ decide (σ.color = i)).length
      have hcol_ge_one : ∀ i < n, 1 ≤ colCount i := by
        intro i hi
        obtain ⟨σ, hσ, hcol⟩ := color_mem_of_isPaintingPlan hPplan (clq i hi)
        rw [htmpl_clq i hi] at hcol
        have hmem : σ ∈ P.filter fun τ ↦ decide (τ.color = i) :=
          List.mem_filter.mpr ⟨hσ, by simp [hcol]⟩
        exact List.length_pos_iff.mpr (List.ne_nil_of_mem hmem)
      let Sidx : Finset ℕ := (Finset.range n).filter fun i ↦ 2 ≤ colCount i
      have hsum_le : ∑ i ∈ Finset.range n, colCount i ≤ P.length := by
        have hdisj : ∀ (l : List (Stroke {v // v ∈ G.vertices} ℕ)),
            ∑ i ∈ Finset.range n, (l.filter fun σ ↦ decide (σ.color = i)).length ≤ l.length := by
          intro l
          induction l with
          | nil => simp
          | cons σ ls ih =>
            simp only [List.filter_cons, List.length_cons]
            have hadd : ∑ i ∈ Finset.range n,
                (if decide (σ.color = i) then (ls.filter fun τ ↦ decide (τ.color = i)).length + 1
                else (ls.filter fun τ ↦ decide (τ.color = i)).length) =
                (∑ i ∈ Finset.range n, (ls.filter fun τ ↦ decide (τ.color = i)).length) +
                  ∑ i ∈ Finset.range n, if σ.color = i then 1 else 0 := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              split_ifs <;> simp_all
            have h1 : (∑ i ∈ Finset.range n, if σ.color = i then 1 else 0) ≤ 1 := by
              by_cases hmem : σ.color ∈ Finset.range n
              · simp [Finset.sum_ite_eq, hmem]
              · simp [Finset.sum_ite_eq, hmem]
            have hsplit : ∑ i ∈ Finset.range n,
                (if decide (σ.color = i) = true then σ :: ls.filter fun τ ↦ decide (τ.color = i)
                else ls.filter fun τ ↦ decide (τ.color = i)).length =
                ∑ i ∈ Finset.range n,
                (if decide (σ.color = i) then (ls.filter fun τ ↦ decide (τ.color = i)).length + 1
                else (ls.filter fun τ ↦ decide (τ.color = i)).length) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              split_ifs <;> simp
            rw [hsplit, hadd]
            omega
        exact hdisj P
      have hSidx_card : Sidx.card ≤ x.k := by
        have hge : n + Sidx.card ≤ ∑ i ∈ Finset.range n, colCount i := by
          have h1 : ∑ i ∈ Finset.range n, (1 + if 2 ≤ colCount i then 1 else 0) ≤
              ∑ i ∈ Finset.range n, colCount i := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hge1 := hcol_ge_one i (Finset.mem_range.mp hi)
            split_ifs with h2 <;> omega
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
            Finset.sum_boole] at h1
          simpa [Sidx] using h1
        change P.length ≤ n + x.k at hPlen
        omega
      let S : Finset ℕ := Sidx.image fun i ↦ V.getD i 0
      refine ⟨S, ?_, ?_, (Finset.card_image_le).trans hSidx_card⟩
      · intro v hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        have hi_lt : i < V.length := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt, Option.getD_some]
        exact x.graph.mem_distinctVertices.mp (List.getElem_mem hi_lt)
      · intro u hu v hv huv
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (x.graph.mem_distinctVertices.mpr hu)
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (x.graph.mem_distinctVertices.mpr hv)
        by_contra hneither
        push Not at hneither
        have hi_not : i ∉ Sidx := fun hmem ↦ hneither.1 (Finset.mem_image.mpr ⟨i, hmem, by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl⟩)
        have hj_not : j ∉ Sidx := fun hmem ↦ hneither.2 (Finset.mem_image.mpr ⟨j, hmem, by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl⟩)
        have hci : colCount i = 1 := by
          have h1 := hcol_ge_one i hi
          have hlt : ¬ 2 ≤ colCount i := fun h2 ↦
            hi_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, h2⟩)
          omega
        have hcj : colCount j = 1 := by
          have h1 := hcol_ge_one j hj
          have hlt : ¬ 2 ≤ colCount j := fun h2 ↦
            hj_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, h2⟩)
          omega
        have huniq : ∀ (c : ℕ), colCount c = 1 →
            ∀ (a b : ℕ) (ha : a < P.length) (hb : b < P.length),
              P[a].color = c → P[b].color = c → a = b := by
          intro c hc a b ha hb hca hcb
          by_contra hab
          have hsub : ∀ (l : List (Stroke {v // v ∈ G.vertices} ℕ)) (a b : ℕ)
              (ha : a < l.length) (hb : b < l.length), a < b →
              l[a].color = c → l[b].color = c →
              2 ≤ (l.filter fun σ ↦ decide (σ.color = c)).length := by
            intro l
            induction l with
            | nil => intro a _ ha; simp at ha
            | cons σ ls ih =>
              intro a b ha hb hlt hca hcb
              cases a with
              | zero =>
                cases b with
                | zero => omega
                | succ b' =>
                  simp only [List.getElem_cons_zero] at hca
                  simp only [List.getElem_cons_succ] at hcb
                  simp only [List.filter_cons, hca, decide_true, ↓reduceIte, List.length_cons]
                  have hmem : ls[b']'(by simpa using hb) ∈
                      ls.filter fun τ ↦ decide (τ.color = c) :=
                    List.mem_filter.mpr ⟨List.getElem_mem _, by simp [hcb]⟩
                  have hpos := List.length_pos_iff.mpr (List.ne_nil_of_mem hmem)
                  omega
              | succ a' =>
                cases b with
                | zero => omega
                | succ b' =>
                  simp only [List.getElem_cons_succ] at hca hcb
                  have hrec := ih a' b' (by simpa using ha) (by simpa using hb) (by omega) hca hcb
                  simp only [List.filter_cons]
                  split_ifs <;> simp <;> omega
          have hc' : (P.filter fun σ ↦ decide (σ.color = c)).length = 1 := hc
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · have h2 := hsub P a b ha hb hlt hca hcb; exact absurd h2 (by rw [hc']; decide)
          · have h2 := hsub P b a hb ha hgt hcb hca; exact absurd h2 (by rw [hc']; decide)
        set ti := finalizingIndex P (clq i hi)
        set tj := finalizingIndex P (clq j hj)
        have hti_fin := mem_finalizedSet_finalizingIndex hPplan (clq i hi)
        have htj_fin := mem_finalizedSet_finalizingIndex hPplan (clq j hj)
        obtain ⟨hti_lt, hti_mem, hti_last⟩ := (mem_finalizedSet_iff).mp hti_fin.1
        obtain ⟨htj_lt, htj_mem, htj_last⟩ := (mem_finalizedSet_iff).mp htj_fin.1
        obtain ⟨_, hti_col⟩ := hti_fin.2
        obtain ⟨_, htj_col⟩ := htj_fin.2
        rw [htmpl_clq i hi] at hti_col
        rw [htmpl_clq j hj] at htj_col
        have hij_ne : i ≠ j := by
          intro hEq
          subst hEq
          exact x.graph.toSimpleGraph.loopless.irrefl _ huv
        have htitj : ti ≠ tj := fun hEq ↦
          hij_ne (hti_col.symm.trans (by simpa [ti, tj, hEq] using htj_col))
        have hcontra : ∀ (a b : ℕ) (ha : a < n) (hb : b < n),
            x.graph.toSimpleGraph.Adj V[b] V[a] →
            colCount b = 1 →
            finalizingIndex P (clq a ha) < finalizingIndex P (clq b hb) → False := by
          intro a b ha hb hab hcb hlt
          have hba_mem : (b, a) ∈ pairs := (mem_vcAdjPairs_iff x.graph (b, a)).mpr ⟨hb, ha, hab⟩
          set tb := finalizingIndex P (clq b hb)
          set ta := finalizingIndex P (clq a ha)
          have hta_fin := mem_finalizedSet_finalizingIndex hPplan (clq a ha)
          have htb_fin := mem_finalizedSet_finalizingIndex hPplan (clq b hb)
          have hz_fin := mem_finalizedSet_finalizingIndex hPplan (pend (b, a) hba_mem)
          obtain ⟨hta_lt, _, hta_last⟩ := (mem_finalizedSet_iff).mp hta_fin.1
          obtain ⟨htb_lt, htb_mem, _⟩ := (mem_finalizedSet_iff).mp htb_fin.1
          obtain ⟨hz_lt, hz_mem, _⟩ := (mem_finalizedSet_iff).mp hz_fin.1
          obtain ⟨_, htb_col⟩ := htb_fin.2
          obtain ⟨_, hz_col⟩ := hz_fin.2
          rw [htmpl_clq b hb] at htb_col
          rw [htmpl_pend (b, a) hba_mem] at hz_col
          have hfz : finalizingIndex P (pend (b, a) hba_mem) = tb :=
            huniq b hcb _ tb hz_lt htb_lt hz_col htb_col
          have hz_mem' : pend (b, a) hba_mem ∈ P[tb].area := by simpa [hfz] using hz_mem
          have harea := hPplan.area_isPaintingArea (List.getElem_mem htb_lt)
          obtain ⟨q⟩ := harea.preconnected ⟨pend (b, a) hba_mem, hz_mem'⟩ ⟨clq b hb, htb_mem⟩
          generalize hx₀ : (⟨pend (b, a) hba_mem, hz_mem'⟩ : P[tb].area) = x₀ at q
          generalize hy₀ : (⟨clq b hb, htb_mem⟩ : P[tb].area) = y₀ at q
          cases q with
          | nil =>
            have hval := congrArg (fun z ↦ z.1.1) (hx₀.trans hy₀.symm)
            dsimp only [pend, clq] at hval
            omega
          | @cons _ w _ hadj _ =>
            rw [← hx₀] at hadj
            have hw_eq : w.1.1 = a := (hpend_adj_iff (b, a) hba_mem w.1).mp hadj
            have hw_clq : w.1 = clq a ha := Subtype.ext hw_eq
            exact hta_last tb htb_lt hlt (hw_clq ▸ w.2)
        rcases lt_or_gt_of_ne htitj with hlt | hgt
        · exact hcontra i j hi hj huv.symm hcj hlt
        · exact hcontra j i hj hi huv hci hgt
    · -- Completeness: a vertex cover `S` of size `≤ x.k` gives a plan of length `≤ n + x.k`.
      rintro ⟨S, hSV, hScov, hScard⟩
      classical
      let Sidx : Finset ℕ := (Finset.range n).filter fun i ↦ V.getD i 0 ∈ S
      have hSidx_card : Sidx.card ≤ x.k := by
        have hinj : Set.InjOn (fun i ↦ V.getD i 0) (Sidx : Set ℕ) := by
          intro i hi j hj hEq
          dsimp only at hEq
          have hi_lt : i < V.length := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          have hj_lt : j < V.length := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt] at hEq
          simp only [Option.getD_some] at hEq
          have := List.nodup_iff_injective_getElem.mp x.graph.nodup_distinctVertices
            (a₁ := ⟨i, hi_lt⟩) (a₂ := ⟨j, hj_lt⟩) hEq
          simpa using this
        have hsub : Sidx.image (fun i ↦ V.getD i 0) ⊆ S := by
          intro v hv
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
          exact (Finset.mem_filter.mp hi).2
        rw [← Finset.card_image_of_injOn hinj]
        exact (Finset.card_le_card hsub).trans hScard
      let starArea (i : ℕ) : Set {v // v ∈ G.vertices} :=
        {v | v.1 = i ∨ (∃ j < n, (i, j) ∈ pairs ∧ (v.1 = j ∨ v.1 = n + i * n + j))}
      have hstar_area : ∀ i (hi : i < n), IsPaintingArea G.induced (starArea i) := by
        intro i hi
        rw [isPaintingArea_iff]
        refine ⟨⟨clq i hi, Or.inl rfl⟩, fun x₁ x₂ ↦ ?_⟩
        have hreach : ∀ y : starArea i,
            (G.induced.induce (starArea i)).Reachable ⟨clq i hi, Or.inl rfl⟩ y := by
          rintro ⟨y, hy⟩
          rcases hy with hyi | ⟨j, hj, hij, hyj | hyp⟩
          · have hEq : (⟨clq i hi, Or.inl rfl⟩ : starArea i) = ⟨y, Or.inl hyi⟩ :=
              Subtype.ext (Subtype.ext hyi.symm)
            rw [hEq]
          · have hij_ne : i ≠ j := by
              have hadj := ((mem_vcAdjPairs_iff x.graph (i, j)).mp hij).2.2
              intro hEq; subst hEq; exact x.graph.toSimpleGraph.loopless.irrefl _ hadj
            have hstep : (G.induced.induce (starArea i)).Adj
                ⟨clq i hi, Or.inl rfl⟩ ⟨y, Or.inr ⟨j, hj, hij, Or.inl hyj⟩⟩ := by
              change G.induced.Adj (clq i hi) y
              have : y = clq j hj := Subtype.ext hyj
              rw [this]; exact hclq_adj i j hi hj hij_ne
            exact hstep.reachable
          · have hij_ne : i ≠ j := by
              have hadj := ((mem_vcAdjPairs_iff x.graph (i, j)).mp hij).2.2
              intro hEq; subst hEq; exact x.graph.toSimpleGraph.loopless.irrefl _ hadj
            have h1 : (G.induced.induce (starArea i)).Adj
                ⟨clq i hi, Or.inl rfl⟩ ⟨clq j hj, Or.inr ⟨j, hj, hij, Or.inl rfl⟩⟩ :=
              hclq_adj i j hi hj hij_ne
            have h2 : (G.induced.induce (starArea i)).Adj
                ⟨clq j hj, Or.inr ⟨j, hj, hij, Or.inl rfl⟩⟩
                ⟨y, Or.inr ⟨j, hj, hij, Or.inr hyp⟩⟩ := by
              change G.induced.Adj (clq j hj) y
              have : y = pend (i, j) hij := Subtype.ext hyp
              rw [this]
              exact ((hpend_adj_iff (i, j) hij (clq j hj)).mpr rfl).symm
            exact h1.reachable.trans h2.reachable
        exact (hreach x₁).symm.trans (hreach x₂)
      set Slist : List ℕ := Sidx.toList
      set Rlist : List ℕ := ((Finset.range n) \ Sidx).toList
      set phase1 : List (Stroke {v // v ∈ G.vertices} ℕ) := Slist.map fun i ↦ ⟨starArea i, i⟩
      set phase2 : List (Stroke {v // v ∈ G.vertices} ℕ) := Rlist.map fun i ↦ ⟨starArea i, i⟩
      set phase3 : List (Stroke {v // v ∈ G.vertices} ℕ) :=
        Slist.map fun i ↦ ⟨{v | v.1 = i}, i⟩
      set P : List (Stroke {v // v ∈ G.vertices} ℕ) := phase1 ++ phase2 ++ phase3
      have hlen1 : phase1.length = Slist.length := List.length_map _
      have hlen2 : phase2.length = Rlist.length := List.length_map _
      have hlen3 : phase3.length = Slist.length := List.length_map _
      have hlen12 : (phase1 ++ phase2).length = phase1.length + phase2.length :=
        List.length_append
      have hlenP : P.length = (phase1 ++ phase2).length + phase3.length := List.length_append
      have hP_ph1 : ∀ (j : ℕ) (hj : j < Slist.length) (hjP : j < P.length),
          P[j]'hjP = ⟨starArea Slist[j], Slist[j]⟩ := by
        intro j hj hjP
        have hj1 : j < phase1.length := by omega
        have hj12 : j < (phase1 ++ phase2).length := by omega
        simp only [P, List.getElem_append_left hj12, List.getElem_append_left hj1,
          phase1, List.getElem_map]
      have hP_ph2 : ∀ (j : ℕ) (hj1 : phase1.length ≤ j) (hj12 : j < (phase1 ++ phase2).length)
          (hjP : j < P.length),
          P[j]'hjP = ⟨starArea (Rlist[j - phase1.length]'(by omega)),
            Rlist[j - phase1.length]'(by omega)⟩ := by
        intro j hj1 hj12 hjP
        simp only [P, List.getElem_append_left hj12, List.getElem_append_right hj1,
          phase2, List.getElem_map]
      have hP_ph3 : ∀ (j : ℕ) (hj12 : (phase1 ++ phase2).length ≤ j) (hjP : j < P.length),
          P[j]'hjP = ⟨{v | v.1 = Slist[j - (phase1 ++ phase2).length]'(by omega)},
            Slist[j - (phase1 ++ phase2).length]'(by omega)⟩ := by
        intro j hj12 hjP
        simp only [P, List.getElem_append_right hj12, phase3, List.getElem_map]
      have hPlen : P.length = n + Sidx.card := by
        have hsub : Sidx ⊆ Finset.range n := Finset.filter_subset _ _
        have hSlen : Slist.length = Sidx.card := Finset.length_toList Sidx
        have hRlen : Rlist.length = n - Sidx.card := by
          rw [Finset.length_toList, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
            Finset.card_range]
        have hle : Sidx.card ≤ n := by simpa using Finset.card_le_card hsub
        omega
      rw [canPaintInLe_iff]
      refine ⟨P, ?_, by change P.length ≤ n + x.k; omega⟩
      rw [isPaintingPlan_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro hnil
        have : P.length = 0 := by simp [hnil]
        omega
      · intro σ hσ
        rcases List.mem_append.mp hσ with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h1
            exact hstar_area i (Finset.mem_range.mp (Finset.mem_filter.mp
              (Finset.mem_toList.mp hi)).1)
          · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h2
            exact hstar_area i (Finset.mem_range.mp (Finset.mem_sdiff.mp
              (Finset.mem_toList.mp hi)).1)
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h3
          have hi_lt : i < n :=
            Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).1
          have hset : ({v : {v // v ∈ G.vertices} | v.1 = i} : Set _) = {clq i hi_lt} := by
            ext v; simp [clq, Subtype.ext_iff]
          rw [hset]
          exact isPaintingArea_singleton _ _
      · funext v
        rw [totalPainting_apply]
        have hmem_v : v.1 ∈ List.range n ++ pairs.map fun p ↦ n + p.1 * n + p.2 := v.2
        rcases List.mem_append.mp hmem_v with hclq_v | hind_v
        · have hi : v.1 < n := List.mem_range.mp hclq_v
          have hv_eq : v = clq v.1 hi := rfl
          rw [hv_eq, htmpl_clq v.1 hi]
          by_cases hS : v.1 ∈ Sidx
          · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hS)
            have hidx' : idx < Slist.length := hidx
            have hget' : Slist[idx]'hidx' = v.1 := hget
            have hk_lt : (phase1 ++ phase2).length + idx < P.length := by omega
            have hPk := hP_ph3 ((phase1 ++ phase2).length + idx) (Nat.le_add_right _ _) hk_lt
            refine (applyPlan_eq_some_of_last (i := (phase1 ++ phase2).length + idx)
              hk_lt ?_ ?_).trans ?_
            · rw [hPk]
              change v.1 = Slist[(phase1 ++ phase2).length + idx - (phase1 ++ phase2).length]
              simp [hget']
            · intro j hj hlt
              rw [hP_ph3 j (by omega) hj]
              intro hEq
              have hj3 : j - (phase1 ++ phase2).length < Slist.length := by omega
              have hval : v.1 = Slist[j - (phase1 ++ phase2).length]'hj3 := hEq
              have hinj := List.nodup_iff_injective_getElem.mp (Finset.nodup_toList Sidx)
                (a₁ := ⟨idx, hidx'⟩) (a₂ := ⟨j - (phase1 ++ phase2).length, hj3⟩)
                (hget'.trans hval)
              simp at hinj
              omega
            · rw [hPk]
              simp [hget']
          · have hR : v.1 ∈ Finset.range n \ Sidx :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hi, hS⟩
            obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hR)
            have hidx' : idx < Rlist.length := hidx
            have hget' : Rlist[idx]'hidx' = v.1 := hget
            have hk12 : phase1.length + idx < (phase1 ++ phase2).length := by omega
            have hk_lt : phase1.length + idx < P.length := by omega
            have hPk := hP_ph2 (phase1.length + idx) (Nat.le_add_right _ _) hk12 hk_lt
            refine (applyPlan_eq_some_of_last (i := phase1.length + idx) hk_lt ?_ ?_).trans ?_
            · rw [hPk]
              exact Or.inl (by simp [clq, hget'])
            · intro j hj hlt
              by_cases hj12 : j < (phase1 ++ phase2).length
              · rw [hP_ph2 j (by omega) hj12 hj]
                have hj2 : j - phase1.length < Rlist.length := by omega
                set r := Rlist[j - phase1.length]'hj2
                have hr_ne : v.1 ≠ r := by
                  intro hEq
                  have hinj := List.nodup_iff_injective_getElem.mp
                    (Finset.nodup_toList (Finset.range n \ Sidx))
                    (a₁ := ⟨idx, hidx'⟩) (a₂ := ⟨j - phase1.length, hj2⟩) (hget'.trans hEq)
                  simp at hinj
                  omega
                rintro (hEq | ⟨w, hw, hrw, hvw | hvp⟩)
                · exact hr_ne hEq
                · have hvw' : w = v.1 := hvw.symm
                  subst hvw'
                  have hadj := ((mem_vcAdjPairs_iff x.graph (r, v.1)).mp hrw).2.2
                  have hr_lt : r < V.length := Finset.mem_range.mp
                    (Finset.mem_sdiff.mp (Finset.mem_toList.mp (List.getElem_mem hj2))).1
                  have hr_notS : r ∉ Sidx :=
                    (Finset.mem_sdiff.mp (Finset.mem_toList.mp (List.getElem_mem hj2))).2
                  have hiV : v.1 < V.length := hi
                  have hcov := hScov V[r] (x.graph.mem_distinctVertices.mp (List.getElem_mem hr_lt))
                    V[v.1] (x.graph.mem_distinctVertices.mp (List.getElem_mem hiV)) hadj
                  rcases hcov with hrS | hvS
                  · exact hr_notS (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, by
                      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_lt]; exact hrS⟩)
                  · exact hS (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiV, by
                      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiV]; exact hvS⟩)
                · dsimp only [clq] at hvp; omega
              · rw [hP_ph3 j (Nat.not_lt.mp hj12) hj]
                have hj3 : j - (phase1 ++ phase2).length < Slist.length := by omega
                intro hEq
                have hmemS : v.1 ∈ Sidx := by
                  have hval : v.1 = Slist[j - (phase1 ++ phase2).length]'hj3 := hEq
                  rw [hval]
                  exact Finset.mem_toList.mp (List.getElem_mem hj3)
                exact hS hmemS
            · rw [hPk]
              simp [hget']
        · obtain ⟨p, hp, hv_val⟩ := List.mem_map.mp hind_v
          have hv_eq : v = pend p hp := Subtype.ext hv_val.symm
          rw [hv_eq, htmpl_pend p hp]
          have hp1 : p.1 < n := ((mem_vcAdjPairs_iff x.graph p).mp hp).1
          have hp2 : p.2 < n := ((mem_vcAdjPairs_iff x.graph p).mp hp).2.1
          have hnot_star : ∀ i < n, i ≠ p.1 → pend p hp ∉ starArea i := by
            intro i hi_lt hi hmem
            rcases hmem with hEq | ⟨j, hj, hij, hEq | hEq⟩
            · dsimp only [pend] at hEq; omega
            · dsimp only [pend] at hEq; omega
            · dsimp only [pend] at hEq
              have h1 : p.1 * n + p.2 = i * n + j := by omega
              have hd1 : (p.1 * n + p.2) / n = p.1 := by
                rw [Nat.mul_comm, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt hp2, Nat.add_zero]
              have hd2 : (i * n + j) / n = i := by
                rw [Nat.mul_comm, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt hj, Nat.add_zero]
              exact hi (Eq.symm (by rw [← hd1, ← hd2, h1]))
          have hnot_ph3 : ∀ i < n,
              pend p hp ∉ ({w : {w // w ∈ G.vertices} | w.1 = i} : Set _) := by
            intro i hi hEq
            change n + p.1 * n + p.2 = i at hEq
            omega
          by_cases hS : p.1 ∈ Sidx
          · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hS)
            have hidx' : idx < Slist.length := hidx
            have hget' : Slist[idx]'hidx' = p.1 := hget
            have hk_lt : idx < P.length := by omega
            have hPk := hP_ph1 idx hidx' hk_lt
            refine (applyPlan_eq_some_of_last (i := idx) hk_lt ?_ ?_).trans ?_
            · rw [hPk, hget']
              exact Or.inr ⟨p.2, hp2, hp, Or.inr rfl⟩
            · intro j hj hlt
              by_cases hj1 : j < phase1.length
              · have hj1' : j < Slist.length := by omega
                rw [hP_ph1 j hj1' hj]
                refine hnot_star _ (Finset.mem_range.mp
                  (Finset.mem_filter.mp (Finset.mem_toList.mp (List.getElem_mem hj1'))).1)
                  fun hEq ↦ ?_
                have hinj := List.nodup_iff_injective_getElem.mp (Finset.nodup_toList Sidx)
                  (a₁ := ⟨j, hj1'⟩) (a₂ := ⟨idx, hidx'⟩) (hEq.trans hget'.symm)
                simp at hinj; omega
              · by_cases hj12 : j < (phase1 ++ phase2).length
                · have hj2 : j - phase1.length < Rlist.length := by omega
                  rw [hP_ph2 j (Nat.not_lt.mp hj1) hj12 hj]
                  refine hnot_star _ (Finset.mem_range.mp
                    (Finset.mem_sdiff.mp (Finset.mem_toList.mp (List.getElem_mem hj2))).1)
                    fun hEq ↦ ?_
                  have hnotS :=
                    (Finset.mem_sdiff.mp (Finset.mem_toList.mp (List.getElem_mem hj2))).2
                  exact hnotS (hEq ▸ hS)
                · have hj3 : j - (phase1 ++ phase2).length < Slist.length := by omega
                  rw [hP_ph3 j (Nat.not_lt.mp hj12) hj]
                  exact hnot_ph3 _ (Finset.mem_range.mp
                    (Finset.mem_filter.mp (Finset.mem_toList.mp (List.getElem_mem hj3))).1)
            · rw [hPk, hget']
          · have hR : p.1 ∈ Finset.range n \ Sidx :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hp1, hS⟩
            obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hR)
            have hidx' : idx < Rlist.length := hidx
            have hget' : Rlist[idx]'hidx' = p.1 := hget
            have hk12 : phase1.length + idx < (phase1 ++ phase2).length := by omega
            have hk_lt : phase1.length + idx < P.length := by omega
            have hPk := hP_ph2 (phase1.length + idx) (Nat.le_add_right _ _) hk12 hk_lt
            refine (applyPlan_eq_some_of_last (i := phase1.length + idx) hk_lt ?_ ?_).trans ?_
            · rw [hPk]
              simp only [Nat.add_sub_cancel_left, hget']
              exact Or.inr ⟨p.2, hp2, hp, Or.inr rfl⟩
            · intro j hj hlt
              by_cases hj12 : j < (phase1 ++ phase2).length
              · have hj2 : j - phase1.length < Rlist.length := by omega
                rw [hP_ph2 j (by omega) hj12 hj]
                refine hnot_star _ (Finset.mem_range.mp
                  (Finset.mem_sdiff.mp (Finset.mem_toList.mp (List.getElem_mem hj2))).1)
                  fun hEq ↦ ?_
                have hinj := List.nodup_iff_injective_getElem.mp
                  (Finset.nodup_toList (Finset.range n \ Sidx))
                  (a₁ := ⟨j - phase1.length, hj2⟩) (a₂ := ⟨idx, hidx'⟩) (hEq.trans hget'.symm)
                simp at hinj; omega
              · have hj3 : j - (phase1 ++ phase2).length < Slist.length := by omega
                rw [hP_ph3 j (Nat.not_lt.mp hj12) hj]
                exact hnot_ph3 _ (Finset.mem_range.mp
                  (Finset.mem_filter.mp (Finset.mem_toList.mp (List.getElem_mem hj3))).1)
            · rw [hPk]
              simp [hget']
  · have hkn_not : ¬ x.k ≤ n := by simpa [n, V] using hkn
    rw [mem_miniaturePaintingLang_iff, Cslib.Complexity.mem_VertexCover_iff_exists_card_le, hcardV]
    constructor
    · intro ⟨_, hpaint⟩
      have hne : Nonempty {v // v ∈ trivialNoSplit.inst.graph.vertices} :=
        ⟨⟨0, by simp [trivialNoSplit]⟩⟩
      exact (not_canPaintInLe_zero trivialNoSplit.inst.graph.induced
        trivialNoSplit.inst.template hpaint).elim
    · intro ⟨hle, _⟩
      exact (hkn_not hle).elim

/-- **Corollary 7 (split graphs)**: **Miniature Painting** restricted to split graphs is
`NP`-complete. -/
theorem npComplete_miniaturePainting_split :
    NPComplete encPaintingDecisionInstance
      (MiniaturePaintingLang (fun inst ↦ inst.graph.induced.IsSplit)) := by
  refine ⟨miniaturePainting_split_mem_NP, ?_⟩
  exact Cslib.Complexity.VertexCover_npComplete.2.trans
    ⟨vertexCoverToSplitPainting, computableInPolyTime_vertexCoverToSplitPainting,
      fun x ↦ (mem_miniaturePainting_split_iff x).symm⟩

end SplitHardness

end Papers.arxiv_2602_00690
