module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Bülte, Philip Mayer, Lars Müller,
   Petra Mutzel, "A Separator-based Algorithm for the Graph Edit Distance Problem",
   arXiv:2608.04583, https://arxiv.org/abs/2608.04583. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
public import Papers.arxiv_2608_04583.Applications

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Polynomial-Time Reductions for QAP and TSP (`main.tex:156, 679-692, 726-763`)

This module certifies the polynomial construction time of the QAP-to-GED and TSP-to-GED
reductions from Sections 2, 5, and Appendix B of Bülte–Mayer–Müller–Mutzel (`arXiv:2608.04583v1`)
in the multi-tape Turing machine model (`Turing.MultiTapeTM.ComputableInPolyTime`, and
`_root_.Computability.ComputableInPolyTime` via `PaperLib.Computability.CslibBridge`), and proves
exact objective correspondence with `Papers.arxiv_2608_04583.Applications`:

1. **Complete-Graph QAP-to-GED Reduction (`thm:qap-complete`, `main.tex:738-752`)**:
   `rawQapToCompleteGed` runs in deterministic polynomial time
   (`rawQapToCompleteGed_computableInPolyTime`) and decodes to `GED(K_n, K_n) = qapOpt`.
2. **Sparse Flow-Graph QAP-to-GED Reduction (`main.tex:690-692, 760-763`)**:
   `rawQapToSparseGed` runs in deterministic polynomial time
   (`rawQapToSparseGed_computableInPolyTime`) and decodes to `GED(G_flow, K_n) = qapOpt`.
3. **Arbitrary-Graph TSP-to-GED Reduction (`main.tex:156, 679-683`)**:
   `rawGraphTspToGed` runs in deterministic polynomial time
   (`rawGraphTspToGed_computableInPolyTime`) and decodes to `GED(C_n, G)`, deciding Hamiltonicity
   and computing `graphTspOpt` when feasible.
-/

public section

namespace Papers.arxiv_2608_04583

open scoped NNReal BigOperators
open SimpleGraph Turing.MultiTapeTM

/-! ### 1. Raw Machine Encodings for QAP, TSP, and GED Instances -/

section RawEncodings

/-- Raw matrix-list encoding of a Koopmans–Beckmann QAP instance over `ℕ`. -/
@[ext]
structure RawQapInput where
  /-- Linear placement cost matrix `b_{i,k}`. -/
  cost : List (List ℕ)
  /-- Flow matrix `f_{i,j}`. -/
  flow : List (List ℕ)
  /-- Distance matrix `d_{k,l}`. -/
  dist : List (List ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Multi-tape binary encoding of `RawQapInput`. -/
enc_structure encRawQapInput : RawQapInput where
  cost : (encList (encList encNat)),
  flow : (encList (encList encNat)),
  dist : (encList (encList encNat))

attribute [local fun_prop] encRawQapInput_cost_polyTime encRawQapInput_flow_polyTime
  encRawQapInput_dist_polyTime encRawQapInput_mk_polyTime

/-- Raw adjacency-and-weight-matrix encoding of an arbitrary-graph TSP instance over `ℕ`. -/
@[ext]
structure RawGraphTspInput where
  /-- Adjacency matrix of `G`. -/
  adj : List (List Bool)
  /-- Symmetric weight matrix `w(u, v)` on `V × V`. -/
  weight : List (List ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Multi-tape binary encoding of `RawGraphTspInput`. -/
enc_structure encRawGraphTspInput : RawGraphTspInput where
  adj : (encList (encList encBool)),
  weight : (encList (encList encNat))

attribute [local fun_prop] encRawGraphTspInput_adj_polyTime encRawGraphTspInput_weight_polyTime
  encRawGraphTspInput_mk_polyTime

/-- Raw adjacency-and-cost encoding of a balanced GED instance over `ℕ`. -/
@[ext]
structure RawGedInput where
  /-- Adjacency matrix of `G`. -/
  adjG : List (List Bool)
  /-- Adjacency matrix of `H`. -/
  adjH : List (List Bool)
  /-- Node edit cost matrix `c_V(v, w)`. -/
  cV : List (List ℕ)
  /-- Edge substitution cost tensor `sub[u₁][u₂][w₁][w₂]`. -/
  subCost : List (List (List (List ℕ)))
  /-- Edge deletion cost matrix `del[u₁][u₂]`. -/
  delCost : List (List ℕ)
  /-- Edge insertion cost matrix `ins[w₁][w₂]`. -/
  insCost : List (List ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Multi-tape binary encoding of `RawGedInput`. -/
enc_structure encRawGedInput : RawGedInput where
  adjG : (encList (encList encBool)),
  adjH : (encList (encList encBool)),
  cV : (encList (encList encNat)),
  subCost : (encList (encList (encList (encList encNat)))),
  delCost : (encList (encList encNat)),
  insCost : (encList (encList encNat))

attribute [local fun_prop] encRawGedInput_adjG_polyTime encRawGedInput_adjH_polyTime
  encRawGedInput_cV_polyTime encRawGedInput_subCost_polyTime
  encRawGedInput_delCost_polyTime encRawGedInput_insCost_polyTime encRawGedInput_mk_polyTime

/-- Matrix entry lookup in `List (List ℕ)` with default `0`. -/
@[expose] def matGet (m : List (List ℕ)) (i j : ℕ) : ℕ :=
  (m.getD i []).getD j 0

/-- Boolean matrix entry lookup in `List (List Bool)` with default `false`. -/
@[expose] def adjGet (m : List (List Bool)) (i j : ℕ) : Bool :=
  (m.getD i []).getD j false

/-- 4-tensor entry lookup in `List (List (List (List ℕ)))` with default `0`. -/
@[expose] def mat4Get (m : List (List (List (List ℕ)))) (i j k l : ℕ) : ℕ :=
  (((m.getD i []).getD j []).getD k []).getD l 0

/-- Unfolding lemma for `matGet`. -/
theorem matGet_eq (m : List (List ℕ)) (i j : ℕ) :
    matGet m i j = (m.getD i []).getD j 0 :=
  rfl

/-- Unfolding lemma for `adjGet`. -/
theorem adjGet_eq (m : List (List Bool)) (i j : ℕ) :
    adjGet m i j = (m.getD i []).getD j false :=
  rfl

/-- Unfolding lemma for `mat4Get`. -/
theorem mat4Get_eq (m : List (List (List (List ℕ)))) (i j k l : ℕ) :
    mat4Get m i j k l = (((m.getD i []).getD j []).getD k []).getD l 0 :=
  rfl

end RawEncodings

/-! ### 2. Polynomial-Time Turing Machine Reductions -/

section PolyTimeReductions

open ComputableInPolyTime

@[local fun_prop]
private lemma matGet_polyTime {α : Type} {enc : α ↪ List Bool}
    {hm_tp : α → List (List ℕ)} {hi hj : α → ℕ}
    (hm : ComputableInPolyTime hm_tp enc (encList (encList encNat)))
    (hhi : ComputableInPolyTime hi enc encUnary)
    (hhj : ComputableInPolyTime hj enc encUnary) :
    ComputableInPolyTime (fun x ↦ matGet (hm_tp x) (hi x) (hj x)) enc encNat := by
  unfold matGet
  fun_prop

@[local fun_prop]
private lemma adjGet_polyTime {α : Type} {enc : α ↪ List Bool}
    {hm_tp : α → List (List Bool)} {hi hj : α → ℕ}
    (hm : ComputableInPolyTime hm_tp enc (encList (encList encBool)))
    (hhi : ComputableInPolyTime hi enc encUnary)
    (hhj : ComputableInPolyTime hj enc encUnary) :
    ComputableInPolyTime (fun x ↦ adjGet (hm_tp x) (hi x) (hj x)) enc encBool := by
  unfold adjGet
  fun_prop

private lemma completeAdj_polyTime {α : Type} {enc : α ↪ List Bool} {fn : α → ℕ}
    (hn : ComputableInPolyTime fn enc encUnary) :
    ComputableInPolyTime
      (fun x ↦ (List.range (fn x)).map fun i ↦
        (List.range (fn x)).map fun j ↦ decide (i ≠ j))
      enc (encList (encList encBool)) := by
  polytime

private lemma zeroMat_polyTime {α : Type} {enc : α ↪ List Bool} {fn : α → ℕ}
    (hn : ComputableInPolyTime fn enc encUnary) :
    ComputableInPolyTime
      (fun x ↦ (List.range (fn x)).map fun _ ↦ (List.range (fn x)).map fun _ ↦ (0 : ℕ))
      enc (encList (encList encNat)) := by
  polytime

private lemma constMat_polyTime {α : Type} {enc : α ↪ List Bool} {fn fv : α → ℕ}
    (hn : ComputableInPolyTime fn enc encUnary)
    (hv : ComputableInPolyTime fv enc encNat) :
    ComputableInPolyTime
      (fun x ↦ (List.range (fn x)).map fun _ ↦ (List.range (fn x)).map fun _ ↦ fv x)
      enc (encList (encList encNat)) := by
  polytime

/-- **Constructive Complete-Graph QAP-to-GED Reduction (`main.tex:738-752`)**: maps `(b, f, d)`
of size `n = b.length` to the complete-graph GED instance `(K_n, K_n, c_V, c_E)`. -/
@[expose] def rawQapToCompleteGed (q : RawQapInput) : RawGedInput :=
  let n := q.cost.length
  let kn := (List.range n).map fun i ↦ (List.range n).map fun j ↦ decide (i ≠ j)
  let cV := (List.range n).map fun i ↦ (List.range n).map fun k ↦
    matGet q.cost i k + matGet q.flow i i * matGet q.dist k k
  let subCost := (List.range n).map fun i ↦ (List.range n).map fun j ↦
    (List.range n).map fun k ↦ (List.range n).map fun l ↦
      (matGet q.flow i j + matGet q.flow j i) * matGet q.dist k l
  let zeroM := (List.range n).map fun _ ↦ (List.range n).map fun _ ↦ (0 : ℕ)
  ⟨kn, kn, cV, subCost, zeroM, zeroM⟩

/-- **Theorem 9 (Polynomial-Time Construction, `main.tex:738-740`)**: `rawQapToCompleteGed` is
computable in deterministic polynomial time on a multi-tape Turing machine. -/
theorem rawQapToCompleteGed_computableInPolyTime :
    ComputableInPolyTime rawQapToCompleteGed encRawQapInput encRawGedInput := by
  unfold rawQapToCompleteGed
  have hn : ComputableInPolyTime (fun q : RawQapInput ↦ q.cost.length)
      encRawQapInput encUnary := by polytime
  have hkn := completeAdj_polyTime hn
  have hcV : ComputableInPolyTime
      (fun q : RawQapInput ↦ (List.range q.cost.length).map fun i ↦
        (List.range q.cost.length).map fun k ↦
          matGet q.cost i k + matGet q.flow i i * matGet q.dist k k)
      encRawQapInput (encList (encList encNat)) := by
    polytime
  have hsub : ComputableInPolyTime
      (fun q : RawQapInput ↦ (List.range q.cost.length).map fun i ↦
        (List.range q.cost.length).map fun j ↦
          (List.range q.cost.length).map fun k ↦
            (List.range q.cost.length).map fun l ↦
              (matGet q.flow i j + matGet q.flow j i) * matGet q.dist k l)
      encRawQapInput (encList (encList (encList (encList encNat)))) := by
    polytime
  have hzero := zeroMat_polyTime hn
  exact encRawGedInput_mk_polyTime hkn hkn hcV hsub hzero hzero

/-- `FinTM2` polynomial-time certificate for `rawQapToCompleteGed`. -/
theorem rawQapToCompleteGed_finTM2_computableInPolyTime :
    _root_.Computability.ComputableInPolyTime encRawQapInput encRawGedInput rawQapToCompleteGed :=
  PaperLib.Computability.computableInPolyTime_of_multiTape
    rawQapToCompleteGed_computableInPolyTime

/-- **Constructive Sparse Flow-Graph QAP-to-GED Reduction (`main.tex:690-692, 760-763`)**: maps
`(b, f, d)` to `(G_flow, K_n, c_V, c_E)` where `G_flow` keeps only nonzero-flow edges and
edge deletions receive prohibitive cost `1 + ∑_{i,j,k,l} (f_{i,j}+f_{j,i}) * d_{k,l}`. -/
@[expose] def rawQapToSparseGed (q : RawQapInput) : RawGedInput :=
  let n := q.cost.length
  let gFlow := (List.range n).map fun i ↦ (List.range n).map fun j ↦
    decide (i ≠ j) && (decide (0 < matGet q.flow i j) || decide (0 < matGet q.flow j i))
  let kn := (List.range n).map fun i ↦ (List.range n).map fun j ↦ decide (i ≠ j)
  let cV := (List.range n).map fun i ↦ (List.range n).map fun k ↦
    matGet q.cost i k + matGet q.flow i i * matGet q.dist k k
  let subCost := (List.range n).map fun i ↦ (List.range n).map fun j ↦
    (List.range n).map fun k ↦ (List.range n).map fun l ↦
      (matGet q.flow i j + matGet q.flow j i) * matGet q.dist k l
  let penalty := 1 +
    ((subCost.map fun a ↦ (a.map fun b ↦ (b.map List.sum).sum).sum).sum)
  let delCost := (List.range n).map fun _ ↦ (List.range n).map fun _ ↦ penalty
  let zeroM := (List.range n).map fun _ ↦ (List.range n).map fun _ ↦ (0 : ℕ)
  ⟨gFlow, kn, cV, subCost, delCost, zeroM⟩

/-- **Polynomial-Time Construction of Sparse QAP-to-GED Reduction (`main.tex:690-692, 760-763`)**:
`rawQapToSparseGed` is computable in deterministic polynomial time on a multi-tape TM. -/
theorem rawQapToSparseGed_computableInPolyTime :
    ComputableInPolyTime rawQapToSparseGed encRawQapInput encRawGedInput := by
  unfold rawQapToSparseGed
  have hn : ComputableInPolyTime (fun q : RawQapInput ↦ q.cost.length)
      encRawQapInput encUnary := by polytime
  have hgFlow : ComputableInPolyTime
      (fun q : RawQapInput ↦ (List.range q.cost.length).map fun i ↦
        (List.range q.cost.length).map fun j ↦
          decide (i ≠ j) && (decide (0 < matGet q.flow i j) || decide (0 < matGet q.flow j i)))
      encRawQapInput (encList (encList encBool)) := by
    polytime
  have hkn := completeAdj_polyTime hn
  have hcV : ComputableInPolyTime
      (fun q : RawQapInput ↦ (List.range q.cost.length).map fun i ↦
        (List.range q.cost.length).map fun k ↦
          matGet q.cost i k + matGet q.flow i i * matGet q.dist k k)
      encRawQapInput (encList (encList encNat)) := by
    polytime
  have hsub : ComputableInPolyTime
      (fun q : RawQapInput ↦ (List.range q.cost.length).map fun i ↦
        (List.range q.cost.length).map fun j ↦
          (List.range q.cost.length).map fun k ↦
            (List.range q.cost.length).map fun l ↦
              (matGet q.flow i j + matGet q.flow j i) * matGet q.dist k l)
      encRawQapInput (encList (encList (encList (encList encNat)))) := by
    polytime
  have hsum4 : ComputableInPolyTime
      (fun x : List (List (List (List ℕ))) ↦
        (x.map fun a ↦ (a.map fun b ↦ (b.map List.sum).sum).sum).sum)
      (encList (encList (encList (encList encNat)))) encNat := by
    polytime
  have hpen : ComputableInPolyTime
      (fun q : RawQapInput ↦ 1 +
        ((((List.range q.cost.length).map fun i ↦ (List.range q.cost.length).map fun j ↦
            (List.range q.cost.length).map fun k ↦ (List.range q.cost.length).map fun l ↦
              (matGet q.flow i j + matGet q.flow j i) * matGet q.dist k l).map
          fun a ↦ (a.map fun b ↦ (b.map List.sum).sum).sum).sum))
      encRawQapInput encNat :=
    binary_add' (ComputableInPolyTime.const 1) (hsum4.comp hsub)
  have hdel := constMat_polyTime hn hpen
  have hzero := zeroMat_polyTime hn
  exact encRawGedInput_mk_polyTime hgFlow hkn hcV hsub hdel hzero

/-- `FinTM2` polynomial-time certificate for `rawQapToSparseGed`. -/
theorem rawQapToSparseGed_finTM2_computableInPolyTime :
    _root_.Computability.ComputableInPolyTime encRawQapInput encRawGedInput rawQapToSparseGed :=
  PaperLib.Computability.computableInPolyTime_of_multiTape
    rawQapToSparseGed_computableInPolyTime

/-- **Constructive Arbitrary-Graph TSP-to-GED Reduction (`main.tex:156, 679-683`)**: maps `(G, w)`
on `n = G.length` vertices to `(C_n, G, 0, c_E)` with deletion penalty `1 + ∑_{k,l} w_{k,l}`. -/
@[expose] def rawGraphTspToGed (t : RawGraphTspInput) : RawGedInput :=
  let n := t.adj.length
  let cycleAdj := (List.range n).map fun i ↦ (List.range n).map fun j ↦
    decide (i ≠ j) && (decide ((i + 1) % n = j) || decide ((j + 1) % n = i))
  let zeroM := (List.range n).map fun _ ↦ (List.range n).map fun _ ↦ (0 : ℕ)
  let subCost := (List.range n).map fun _ ↦ (List.range n).map fun _ ↦
    (List.range n).map fun k ↦ (List.range n).map fun l ↦ matGet t.weight k l
  let penalty := 1 + (t.weight.map List.sum).sum
  let delCost := (List.range n).map fun _ ↦ (List.range n).map fun _ ↦ penalty
  ⟨cycleAdj, t.adj, zeroM, subCost, delCost, zeroM⟩

/-- **Polynomial-Time Construction of TSP-to-GED Reduction (`main.tex:156, 679-683`)**:
`rawGraphTspToGed` is computable in deterministic polynomial time on a multi-tape TM. -/
theorem rawGraphTspToGed_computableInPolyTime :
    ComputableInPolyTime rawGraphTspToGed encRawGraphTspInput encRawGedInput := by
  unfold rawGraphTspToGed
  have hn : ComputableInPolyTime (fun t : RawGraphTspInput ↦ t.adj.length)
      encRawGraphTspInput encUnary := by polytime
  have hadj : ComputableInPolyTime (fun t : RawGraphTspInput ↦ t.adj)
      encRawGraphTspInput (encList (encList encBool)) := by polytime
  have hcyc : ComputableInPolyTime
      (fun t : RawGraphTspInput ↦ (List.range t.adj.length).map fun i ↦
        (List.range t.adj.length).map fun j ↦
          decide (i ≠ j) &&
            (decide ((i + 1) % t.adj.length = j) || decide ((j + 1) % t.adj.length = i)))
      encRawGraphTspInput (encList (encList encBool)) := by
    polytime
  have hzero := zeroMat_polyTime hn
  have hsub : ComputableInPolyTime
      (fun t : RawGraphTspInput ↦ (List.range t.adj.length).map fun _ ↦
        (List.range t.adj.length).map fun _ ↦
          (List.range t.adj.length).map fun k ↦
            (List.range t.adj.length).map fun l ↦ matGet t.weight k l)
      encRawGraphTspInput (encList (encList (encList (encList encNat)))) := by
    polytime
  have hpen : ComputableInPolyTime
      (fun t : RawGraphTspInput ↦ 1 + (t.weight.map List.sum).sum)
      encRawGraphTspInput encNat := by
    polytime
  have hdel := constMat_polyTime hn hpen
  exact encRawGedInput_mk_polyTime hcyc hadj hzero hsub hdel hzero

/-- `FinTM2` polynomial-time certificate for `rawGraphTspToGed`. -/
theorem rawGraphTspToGed_finTM2_computableInPolyTime :
    _root_.Computability.ComputableInPolyTime encRawGraphTspInput encRawGedInput rawGraphTspToGed :=
  PaperLib.Computability.computableInPolyTime_of_multiTape
    rawGraphTspToGed_computableInPolyTime

end PolyTimeReductions

/-! ### 3. Semantic Decoding Bridge to GED, QAP, and TSP -/

section SemanticBridge

/-- Decode the source graph `G` of a `RawGedInput` as a symmetrized loopless `SimpleGraph`. -/
@[expose] def RawGedInput.toGraphG (g : RawGedInput) : SimpleGraph (Fin g.adjG.length) where
  Adj i j := i ≠ j ∧ (adjGet g.adjG i.1 j.1 = true ∨ adjGet g.adjG j.1 i.1 = true)
  symm := ⟨fun _ _ ⟨hne, hor⟩ ↦ ⟨hne.symm, hor.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Decode the target graph `H` of a `RawGedInput` as a symmetrized loopless `SimpleGraph`. -/
@[expose] def RawGedInput.toGraphH (g : RawGedInput) : SimpleGraph (Fin g.adjH.length) where
  Adj i j := i ≠ j ∧ (adjGet g.adjH i.1 j.1 = true ∨ adjGet g.adjH j.1 i.1 = true)
  symm := ⟨fun _ _ ⟨hne, hor⟩ ↦ ⟨hne.symm, hor.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Decode the node edit cost matrix `c_V` of a `RawGedInput`. -/
@[expose] def RawGedInput.toNodeCost (g : RawGedInput)
    (i : Fin g.adjG.length) (k : Fin g.adjH.length) : ℝ≥0 :=
  (matGet g.cV i.1 k.1 : ℝ≥0)

/-- Decode the edge edit cost model of a `RawGedInput`, canonically ordering each pair's endpoints
via `(min, max)` so `Sym2.lift` applies to arbitrary tensors. -/
@[expose] def RawGedInput.toEdgeCost (g : RawGedInput) :
    EdgeEditCost g.toGraphG g.toGraphH where
  sub e f :=
    Sym2.lift₂
      ⟨fun (i j : Fin g.adjG.length) (k l : Fin g.adjH.length) ↦
        (mat4Get g.subCost (min i.1 j.1) (max i.1 j.1) (min k.1 l.1) (max k.1 l.1) : ℝ≥0),
        fun i j k l ↦ by simp [min_comm, max_comm]⟩ e f
  del e :=
    Sym2.lift
      ⟨fun i j : Fin g.adjG.length ↦ (matGet g.delCost (min i.1 j.1) (max i.1 j.1) : ℝ≥0),
        fun i j ↦ by simp [min_comm, max_comm]⟩ e
  ins f :=
    Sym2.lift
      ⟨fun k l : Fin g.adjH.length ↦ (matGet g.insCost (min k.1 l.1) (max k.1 l.1) : ℝ≥0),
        fun k l ↦ by simp [min_comm, max_comm]⟩ f

/-- Encode any `ℕ`-valued symmetric QAP instance on `Fin n` as a `RawQapInput`. -/
@[expose] def qapToRaw {n : ℕ} (cost flow dist : Fin n → Fin n → ℕ) : RawQapInput where
  cost := (List.range n).map fun i ↦ (List.range n).map fun k ↦
    if hi : i < n then if hk : k < n then cost ⟨i, hi⟩ ⟨k, hk⟩ else 0 else 0
  flow := (List.range n).map fun i ↦ (List.range n).map fun j ↦
    if hi : i < n then if hj : j < n then flow ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0
  dist := (List.range n).map fun k ↦ (List.range n).map fun l ↦
    if hk : k < n then if hl : l < n then dist ⟨k, hk⟩ ⟨l, hl⟩ else 0 else 0

/-- Lift `ℕ`-valued QAP matrices with symmetric distances to `QapInstance (Fin n)`. -/
@[expose] def natQapInstance {n : ℕ} (cost flow dist : Fin n → Fin n → ℕ)
    (hsymm : ∀ k l, dist k l = dist l k) : QapInstance (Fin n) where
  cost i k := (cost i k : ℝ≥0)
  flow i j := (flow i j : ℝ≥0)
  dist k l := (dist k l : ℝ≥0)
  dist_symm k l := by exact_mod_cast hsymm k l

private lemma matGet_qapToRaw {n : ℕ} (m : Fin n → Fin n → ℕ) (i j : Fin n) :
    matGet ((List.range n).map fun a ↦ (List.range n).map fun b ↦
      if ha : a < n then if hb : b < n then m ⟨a, ha⟩ ⟨b, hb⟩ else 0 else 0) i.1 j.1 = m i j := by
  simp [matGet, List.getD_eq_getElem?_getD, i.2, j.2]

private lemma rawQapToCompleteGed_adjG_length {n : ℕ} (cost flow dist : Fin n → Fin n → ℕ) :
    (rawQapToCompleteGed (qapToRaw cost flow dist)).adjG.length = n := by
  simp [rawQapToCompleteGed, qapToRaw]

private lemma rawQapToCompleteGed_adjH_length {n : ℕ} (cost flow dist : Fin n → Fin n → ℕ) :
    (rawQapToCompleteGed (qapToRaw cost flow dist)).adjH.length = n := by
  simp [rawQapToCompleteGed, qapToRaw]

private lemma rawQapToSparseGed_adjG_length {n : ℕ} (cost flow dist : Fin n → Fin n → ℕ) :
    (rawQapToSparseGed (qapToRaw cost flow dist)).adjG.length = n := by
  simp [rawQapToSparseGed, qapToRaw]

private lemma rawQapToSparseGed_adjH_length {n : ℕ} (cost flow dist : Fin n → Fin n → ℕ) :
    (rawQapToSparseGed (qapToRaw cost flow dist)).adjH.length = n := by
  simp [rawQapToSparseGed, qapToRaw]

private lemma matGet_zeroMat (n a b : ℕ) :
    matGet ((List.range n).map fun _ ↦ (List.range n).map fun _ ↦ (0 : ℕ)) a b = 0 := by
  by_cases ha : a < n <;> by_cases hb : b < n <;>
    simp [matGet, List.getD_eq_getElem?_getD, ha, hb]

private lemma adjGet_completeAdj {n : ℕ} (a b : Fin n) :
    adjGet ((List.range n).map fun i ↦ (List.range n).map fun j ↦ decide (i ≠ j)) a.1 b.1 =
      decide (a ≠ b) := by
  simp [adjGet, List.getD_eq_getElem?_getD, a.2, b.2, Fin.ext_iff]

private lemma matGet_qapNodeCostMat {n : ℕ} (cost flow dist : Fin n → Fin n → ℕ) (v w : Fin n) :
    matGet
      ((List.range n).map fun i ↦ (List.range n).map fun k ↦
        matGet (qapToRaw cost flow dist).cost i k +
          matGet (qapToRaw cost flow dist).flow i i *
            matGet (qapToRaw cost flow dist).dist k k) v.1 w.1 =
      cost v w + flow v v * dist w w := by
  simp only [matGet, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range,
    v.2, w.2, Option.map_some, Option.getD_some]
  have h1 : matGet (qapToRaw cost flow dist).cost v.1 w.1 = cost v w := matGet_qapToRaw cost v w
  have h2 : matGet (qapToRaw cost flow dist).flow v.1 v.1 = flow v v := matGet_qapToRaw flow v v
  have h3 : matGet (qapToRaw cost flow dist).dist w.1 w.1 = dist w w := matGet_qapToRaw dist w w
  simp only [matGet, List.getD_eq_getElem?_getD] at h1 h2 h3
  rw [h1, h2, h3]

private lemma mat4Get_qapSubCost {n : ℕ} (cost flow dist : Fin n → Fin n → ℕ)
    (a b c d : Fin n) :
    mat4Get (rawQapToCompleteGed (qapToRaw cost flow dist)).subCost a.1 b.1 c.1 d.1 =
      (flow a b + flow b a) * dist c d := by
  have hlen : (qapToRaw cost flow dist).cost.length = n := by simp [qapToRaw]
  simp only [mat4Get, rawQapToCompleteGed, hlen, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range, a.2, b.2, c.2, d.2, Option.map_some, Option.getD_some]
  have h1 : matGet (qapToRaw cost flow dist).flow a.1 b.1 = flow a b := matGet_qapToRaw flow a b
  have h2 : matGet (qapToRaw cost flow dist).flow b.1 a.1 = flow b a := matGet_qapToRaw flow b a
  have h3 : matGet (qapToRaw cost flow dist).dist c.1 d.1 = dist c d := matGet_qapToRaw dist c d
  rw [h1, h2, h3]

private lemma mat4Get_qapSparseSubCost {n : ℕ} (cost flow dist : Fin n → Fin n → ℕ)
    (a b c d : Fin n) :
    mat4Get (rawQapToSparseGed (qapToRaw cost flow dist)).subCost a.1 b.1 c.1 d.1 =
      (flow a b + flow b a) * dist c d :=
  mat4Get_qapSubCost cost flow dist a b c d

private lemma qap_symm_edge_cost_eq {n : ℕ} (flow dist : Fin n → Fin n → ℕ)
    (hsymm : ∀ k l, dist k l = dist l k) (i j a b : Fin n) :
    (((flow ⟨min i.1 j.1, lt_of_le_of_lt (min_le_left _ _) i.2⟩
        ⟨max i.1 j.1, max_lt i.2 j.2⟩ +
      flow ⟨max i.1 j.1, max_lt i.2 j.2⟩
        ⟨min i.1 j.1, lt_of_le_of_lt (min_le_left _ _) i.2⟩) *
      dist ⟨min a.1 b.1, lt_of_le_of_lt (min_le_left _ _) a.2⟩
        ⟨max a.1 b.1, max_lt a.2 b.2⟩ : ℕ) : ℝ≥0) =
      ((flow i j : ℝ≥0) + (flow j i : ℝ≥0)) * (dist a b : ℝ≥0) := by
  have hd := hsymm a b
  rcases le_total i.1 j.1 with hij_le | hji_le <;> rcases le_total a.1 b.1 with hab_le | hba_le
  · simp only [Nat.min_eq_left hij_le, Nat.max_eq_right hij_le,
      Nat.min_eq_left hab_le, Nat.max_eq_right hab_le, Nat.cast_mul, Nat.cast_add]
  · simp only [Nat.min_eq_left hij_le, Nat.max_eq_right hij_le,
      Nat.min_eq_right hba_le, Nat.max_eq_left hba_le, hd, Nat.cast_mul, Nat.cast_add]
  · simp only [Nat.min_eq_right hji_le, Nat.max_eq_left hji_le,
      Nat.min_eq_left hab_le, Nat.max_eq_right hab_le, Nat.cast_mul, Nat.cast_add]
    rw [add_comm]
  · simp only [Nat.min_eq_right hji_le, Nat.max_eq_left hji_le,
      Nat.min_eq_right hba_le, Nat.max_eq_left hba_le, hd, Nat.cast_mul, Nat.cast_add]
    rw [add_comm]

/-- **Semantic Equivalence for Polynomial-Time Complete-Graph QAP Reduction (`main.tex:738-752`)**:
for any `ℕ`-valued QAP instance with symmetric distances, decoding the polynomial-time machine
output `rawQapToCompleteGed (qapToRaw cost flow dist)` has GED equal to `qapOpt`. -/
theorem ged_rawQapToCompleteGed_eq_qapOpt {n : ℕ} (cost flow dist : Fin n → Fin n → ℕ)
    (hsymm : ∀ k l, dist k l = dist l k) :
    let g := rawQapToCompleteGed (qapToRaw cost flow dist)
    ged g.toGraphG g.toGraphH g.toNodeCost g.toEdgeCost =
      qapOpt (natQapInstance cost flow dist hsymm) := by
  intro g
  let eG : Fin n ≃ Fin g.adjG.length :=
    finCongr (rawQapToCompleteGed_adjG_length cost flow dist).symm
  let eH : Fin n ≃ Fin g.adjH.length :=
    finCongr (rawQapToCompleteGed_adjH_length cost flow dist).symm
  have heG_val : ∀ x : Fin n, (eG x).1 = x.1 := fun _ ↦ rfl
  have heH_val : ∀ x : Fin n, (eH x).1 = x.1 := fun _ ↦ rfl
  have hlen : (qapToRaw cost flow dist).cost.length = n := by simp [qapToRaw]
  have hcomapG : g.toGraphG.comap eG = (⊤ : SimpleGraph (Fin n)) := by
    ext i j
    simp only [SimpleGraph.comap_adj, RawGedInput.toGraphG, SimpleGraph.top_adj, heG_val]
    have h1 : adjGet g.adjG i.1 j.1 = decide (i ≠ j) := by
      simpa [g, rawQapToCompleteGed, hlen] using adjGet_completeAdj i j
    constructor
    · rintro ⟨hne, _⟩; exact fun h ↦ hne (congrArg eG h)
    · intro hij
      refine ⟨eG.injective.ne hij, Or.inl ?_⟩
      simpa [h1] using hij
  have hcomapH : g.toGraphH.comap eH = (⊤ : SimpleGraph (Fin n)) := by
    ext k l
    simp only [SimpleGraph.comap_adj, RawGedInput.toGraphH, SimpleGraph.top_adj, heH_val]
    have h1 : adjGet g.adjH k.1 l.1 = decide (k ≠ l) := by
      simpa [g, rawQapToCompleteGed, hlen] using adjGet_completeAdj k l
    constructor
    · rintro ⟨hne, _⟩; exact fun h ↦ hne (congrArg eH h)
    · intro hkl
      refine ⟨eH.injective.ne hkl, Or.inl ?_⟩
      simpa [h1] using hkl
  have hrew := ged_comap_equiv g.toNodeCost g.toEdgeCost eG eH
  rw [← hrew]
  have hcV : (fun v w ↦ g.toNodeCost (eG v) (eH w)) =
      qapNodeCost (natQapInstance cost flow dist hsymm) := by
    ext v w
    rw [qapNodeCost_eq]
    have hmat : g.toNodeCost (eG v) (eH w) = (cost v w + flow v v * dist w w : ℕ) := by
      rw [RawGedInput.toNodeCost, heG_val, heH_val]
      simpa [g, rawQapToCompleteGed, hlen] using
        congrArg (Nat.cast : ℕ → ℝ≥0) (matGet_qapNodeCostMat cost flow dist v w)
    rw [hmat]
    simp [natQapInstance]
  have hged_eq :
      ged (g.toGraphG.comap eG) (g.toGraphH.comap eH)
          (fun v w ↦ g.toNodeCost (eG v) (eH w)) (g.toEdgeCost.comap eG eH) =
        ged (⊤ : SimpleGraph (Fin n)) (⊤ : SimpleGraph (Fin n))
          (qapNodeCost (natQapInstance cost flow dist hsymm))
          (qapEdgeCost ⊤ (natQapInstance cost flow dist hsymm)) := by
    rw [ged_eq_iInf, ged_eq_iInf]
    refine iInf_congr fun φ ↦ ?_
    rw [inducedEditCost_eq_add, inducedEditCost_eq_add, hcV]
    congr 1
    rw [edgeEditCost_eq_sum, edgeEditCost_eq_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [mem_potEdges_iff] at he
    refine Sym2.ind (fun i j hij ↦ ?_) e he
    have hij' : i ≠ j := by simpa using hij
    have hphi : φ i ≠ φ j := φ.injective.ne hij'
    have heG : s(i, j) ∈ (g.toGraphG.comap eG).edgeSet := by rw [hcomapG]; exact hij'
    have hfH : Sym2.map φ s(i, j) ∈ (g.toGraphH.comap eH).edgeSet := by
      rw [hcomapH]; exact hphi
    have heT : s(i, j) ∈ (⊤ : SimpleGraph (Fin n)).edgeSet := hij'
    have hfT : Sym2.map φ s(i, j) ∈ (⊤ : SimpleGraph (Fin n)).edgeSet := hphi
    rw [(g.toEdgeCost.comap eG eH).eval_of_mem_of_mem heG hfH,
      (qapEdgeCost ⊤ (natQapInstance cost flow dist hsymm)).eval_of_mem_of_mem heT hfT]
    simp only [EdgeEditCost.comap_sub, Sym2.map_mk]
    rw [qapEdgeCost_sub]
    simp only [RawGedInput.toEdgeCost, Sym2.lift₂_mk, natQapInstance, heG_val, heH_val]
    have hminG : min i.1 j.1 < n := lt_of_le_of_lt (min_le_left _ _) i.2
    have hmaxG : max i.1 j.1 < n := max_lt i.2 j.2
    have hminH : min (φ i).1 (φ j).1 < n := lt_of_le_of_lt (min_le_left _ _) (φ i).2
    have hmaxH : max (φ i).1 (φ j).1 < n := max_lt (φ i).2 (φ j).2
    have hsub : mat4Get g.subCost (min i.1 j.1) (max i.1 j.1)
          (min (φ i).1 (φ j).1) (max (φ i).1 (φ j).1) =
        (flow ⟨min i.1 j.1, hminG⟩ ⟨max i.1 j.1, hmaxG⟩ +
          flow ⟨max i.1 j.1, hmaxG⟩ ⟨min i.1 j.1, hminG⟩) *
          dist ⟨min (φ i).1 (φ j).1, hminH⟩ ⟨max (φ i).1 (φ j).1, hmaxH⟩ :=
      mat4Get_qapSubCost cost flow dist ⟨min i.1 j.1, hminG⟩ ⟨max i.1 j.1, hmaxG⟩
        ⟨min (φ i).1 (φ j).1, hminH⟩ ⟨max (φ i).1 (φ j).1, hmaxH⟩
    rw [hsub]
    exact qap_symm_edge_cost_eq flow dist hsymm i j (φ i) (φ j)
  rw [hged_eq, ged_qapToCompleteGed_eq_qapOpt]

/-- **Semantic Equivalence for Polynomial-Time Sparse QAP Reduction (`main.tex:760-763`)**:
decoding the polynomial-time machine output `rawQapToSparseGed (qapToRaw cost flow dist)` has GED
equal to `qapOpt`, with underlying facility graph `qapFlowGraph`. -/
theorem ged_rawQapToSparseGed_eq_qapOpt {n : ℕ} (cost flow dist : Fin n → Fin n → ℕ)
    (hsymm : ∀ k l, dist k l = dist l k) :
    let g := rawQapToSparseGed (qapToRaw cost flow dist)
    ged g.toGraphG g.toGraphH g.toNodeCost g.toEdgeCost =
      qapOpt (natQapInstance cost flow dist hsymm) := by
  intro g
  let q := natQapInstance cost flow dist hsymm
  let eG : Fin n ≃ Fin g.adjG.length := finCongr (rawQapToSparseGed_adjG_length cost flow dist).symm
  let eH : Fin n ≃ Fin g.adjH.length := finCongr (rawQapToSparseGed_adjH_length cost flow dist).symm
  have heG_val : ∀ x : Fin n, (eG x).1 = x.1 := fun _ ↦ rfl
  have heH_val : ∀ x : Fin n, (eH x).1 = x.1 := fun _ ↦ rfl
  have hlen : (qapToRaw cost flow dist).cost.length = n := by simp [qapToRaw]
  have hcomapG : g.toGraphG.comap eG = qapFlowGraph q := by
    ext i j
    rw [SimpleGraph.comap_adj, qapFlowGraph_adj]
    simp only [RawGedInput.toGraphG, q, natQapInstance, heG_val]
    have hmat : ∀ a b : Fin n, a ≠ b →
        (adjGet g.adjG a.1 b.1 = true ↔ flow a b ≠ 0 ∨ flow b a ≠ 0) := by
      intro a b hab
      have hm_ab : matGet (qapToRaw cost flow dist).flow a.1 b.1 = flow a b :=
        matGet_qapToRaw flow a b
      have hm_ba : matGet (qapToRaw cost flow dist).flow b.1 a.1 = flow b a :=
        matGet_qapToRaw flow b a
      simp only [adjGet, g, rawQapToSparseGed, hlen, List.getD_eq_getElem?_getD, a.2, b.2,
        List.getElem?_map, List.getElem?_range, Option.map_some, Option.getD_some, Bool.and_eq_true,
        decide_eq_true_eq, Bool.or_eq_true, hm_ab, hm_ba]
      exact ⟨fun ⟨_, h⟩ ↦ Or.imp Nat.pos_iff_ne_zero.mp Nat.pos_iff_ne_zero.mp h,
        fun h ↦ ⟨Fin.val_ne_of_ne hab,
          Or.imp Nat.pos_of_ne_zero Nat.pos_of_ne_zero h⟩⟩
    constructor
    · rintro ⟨hne, hor⟩
      have hij : i ≠ j := fun h ↦ hne (congrArg eG h)
      refine ⟨hij, ?_⟩
      rcases hor with h | h
      · have h1 := (hmat i j hij).mp h
        exact Or.imp Nat.cast_ne_zero.mpr Nat.cast_ne_zero.mpr h1
      · have h2 := (hmat j i hij.symm).mp h
        exact (Or.imp Nat.cast_ne_zero.mpr Nat.cast_ne_zero.mpr h2).symm
    · rintro ⟨hij, hor⟩
      refine ⟨eG.injective.ne hij, Or.inl ((hmat i j hij).mpr ?_)⟩
      exact Or.imp Nat.cast_ne_zero.mp Nat.cast_ne_zero.mp hor
  have hcomapH : g.toGraphH.comap eH = (⊤ : SimpleGraph (Fin n)) := by
    ext k l
    simp only [SimpleGraph.comap_adj, RawGedInput.toGraphH, SimpleGraph.top_adj, heH_val]
    have h1 : adjGet g.adjH k.1 l.1 = decide (k ≠ l) := by
      simpa [g, rawQapToSparseGed, hlen] using adjGet_completeAdj k l
    constructor
    · rintro ⟨hne, _⟩; exact fun h ↦ hne (congrArg eH h)
    · intro hkl
      refine ⟨eH.injective.ne hkl, Or.inl ?_⟩
      simpa [h1] using hkl
  have hrew := ged_comap_equiv g.toNodeCost g.toEdgeCost eG eH
  rw [← hrew]
  have hcV : (fun v w ↦ g.toNodeCost (eG v) (eH w)) = qapNodeCost q := by
    ext v w
    rw [qapNodeCost_eq]
    have hmat : g.toNodeCost (eG v) (eH w) = (cost v w + flow v v * dist w w : ℕ) := by
      rw [RawGedInput.toNodeCost, heG_val, heH_val]
      simpa [g, rawQapToSparseGed, hlen] using
        congrArg (Nat.cast : ℕ → ℝ≥0) (matGet_qapNodeCostMat cost flow dist v w)
    rw [hmat]
    simp [q, natQapInstance]
  have hged_eq :
      ged (g.toGraphG.comap eG) (g.toGraphH.comap eH)
          (fun v w ↦ g.toNodeCost (eG v) (eH w)) (g.toEdgeCost.comap eG eH) =
        ged (qapFlowGraph q) (⊤ : SimpleGraph (Fin n))
          (qapNodeCost q) (qapEdgeCost (qapFlowGraph q) q) := by
    rw [ged_eq_iInf, ged_eq_iInf]
    refine iInf_congr fun φ ↦ ?_
    rw [inducedEditCost_eq_add, inducedEditCost_eq_add, hcV]
    congr 1
    rw [edgeEditCost_eq_sum, edgeEditCost_eq_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [mem_potEdges_iff] at he
    refine Sym2.ind (fun i j hij ↦ ?_) e he
    have hij' : i ≠ j := by simpa using hij
    have hphi : φ i ≠ φ j := φ.injective.ne hij'
    have hfH : Sym2.map φ s(i, j) ∈ (g.toGraphH.comap eH).edgeSet := by
      rw [hcomapH]; exact hphi
    have hfT : Sym2.map φ s(i, j) ∈ (⊤ : SimpleGraph (Fin n)).edgeSet := hphi
    by_cases heQ : s(i, j) ∈ (qapFlowGraph q).edgeSet
    · have heG : s(i, j) ∈ (g.toGraphG.comap eG).edgeSet := by rw [hcomapG]; exact heQ
      rw [(g.toEdgeCost.comap eG eH).eval_of_mem_of_mem heG hfH,
        (qapEdgeCost (qapFlowGraph q) q).eval_of_mem_of_mem heQ hfT]
      simp only [EdgeEditCost.comap_sub, Sym2.map_mk]
      rw [qapEdgeCost_sub]
      simp only [RawGedInput.toEdgeCost, Sym2.lift₂_mk, q, natQapInstance, heG_val, heH_val]
      have hminG : min i.1 j.1 < n := lt_of_le_of_lt (min_le_left _ _) i.2
      have hmaxG : max i.1 j.1 < n := max_lt i.2 j.2
      have hminH : min (φ i).1 (φ j).1 < n := lt_of_le_of_lt (min_le_left _ _) (φ i).2
      have hmaxH : max (φ i).1 (φ j).1 < n := max_lt (φ i).2 (φ j).2
      have hsub : mat4Get g.subCost (min i.1 j.1) (max i.1 j.1)
            (min (φ i).1 (φ j).1) (max (φ i).1 (φ j).1) =
          (flow ⟨min i.1 j.1, hminG⟩ ⟨max i.1 j.1, hmaxG⟩ +
            flow ⟨max i.1 j.1, hmaxG⟩ ⟨min i.1 j.1, hminG⟩) *
            dist ⟨min (φ i).1 (φ j).1, hminH⟩ ⟨max (φ i).1 (φ j).1, hmaxH⟩ :=
        mat4Get_qapSparseSubCost cost flow dist ⟨min i.1 j.1, hminG⟩ ⟨max i.1 j.1, hmaxG⟩
          ⟨min (φ i).1 (φ j).1, hminH⟩ ⟨max (φ i).1 (φ j).1, hmaxH⟩
      rw [hsub]
      exact qap_symm_edge_cost_eq flow dist hsymm i j (φ i) (φ j)
    · have heG : s(i, j) ∉ (g.toGraphG.comap eG).edgeSet := by rw [hcomapG]; exact heQ
      rw [(g.toEdgeCost.comap eG eH).eval_of_notMem_of_mem heG hfH,
        (qapEdgeCost (qapFlowGraph q) q).eval_of_notMem_of_mem heQ hfT]
      simp only [EdgeEditCost.comap_ins, Sym2.map_mk]
      rw [qapEdgeCost_ins]
      simp only [RawGedInput.toEdgeCost, Sym2.lift_mk, heH_val]
      have hins : matGet g.insCost (min (φ i).1 (φ j).1) (max (φ i).1 (φ j).1) = 0 := by
        simpa [g, rawQapToSparseGed, hlen] using
          matGet_zeroMat n (min (φ i).1 (φ j).1) (max (φ i).1 (φ j).1)
      simp [hins]
  rw [hged_eq, ged_qapToSparseGed_eq_qapOpt]

/-- Encode a `ℕ`-valued symmetric TSP graph instance `(G, weight)` on `Fin n` as a
`RawGraphTspInput`. -/
@[expose] def graphTspToRaw {n : ℕ} (G : SimpleGraph (Fin n)) (weight : Fin n → Fin n → ℕ)
    [DecidableRel G.Adj] : RawGraphTspInput where
  adj := (List.range n).map fun i ↦ (List.range n).map fun j ↦
    if hi : i < n then if hj : j < n then decide (G.Adj ⟨i, hi⟩ ⟨j, hj⟩) else false
    else false
  weight := (List.range n).map fun k ↦ (List.range n).map fun l ↦
    if hk : k < n then if hl : l < n then weight ⟨k, hk⟩ ⟨l, hl⟩ else 0 else 0

/-- Lift `ℕ`-valued graph TSP data with symmetric weights to `GraphTspInstance (Fin n)`. -/
@[expose] def natGraphTspInstance {n : ℕ} (G : SimpleGraph (Fin n))
    (weight : Fin n → Fin n → ℕ) (hsymm : ∀ k l, weight k l = weight l k) :
    GraphTspInstance (Fin n) where
  graph := G
  weight k l := (weight k l : ℝ≥0)
  weight_symm k l := by exact_mod_cast hsymm k l

/-- Deletion penalty `1 + ∑_{k,l} w_{k,l}` used by `rawGraphTspToGed`. -/
@[expose] def rawGraphTspPenalty (t : RawGraphTspInput) : ℕ :=
  1 + (t.weight.map List.sum).sum

/-- Semantic formula for `rawGraphTspPenalty`. -/
theorem rawGraphTspPenalty_eq (t : RawGraphTspInput) :
    rawGraphTspPenalty t = 1 + (t.weight.map List.sum).sum :=
  rfl

private lemma adjGet_graphTspToRaw {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (weight : Fin n → Fin n → ℕ) (i j : Fin n) :
    adjGet (graphTspToRaw G weight).adj i.1 j.1 = decide (G.Adj i j) := by
  simp [adjGet, graphTspToRaw, List.getD_eq_getElem?_getD, i.2, j.2]

private lemma matGet_graphTspToRaw {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (weight : Fin n → Fin n → ℕ) (k l : Fin n) :
    matGet (graphTspToRaw G weight).weight k.1 l.1 = weight k l := by
  simp [matGet, graphTspToRaw, List.getD_eq_getElem?_getD, k.2, l.2]

private lemma rawGraphTspToGed_adjG_length {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (weight : Fin n → Fin n → ℕ) :
    (rawGraphTspToGed (graphTspToRaw G weight)).adjG.length = n := by
  simp [rawGraphTspToGed, graphTspToRaw]

private lemma rawGraphTspToGed_adjH_length {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (weight : Fin n → Fin n → ℕ) :
    (rawGraphTspToGed (graphTspToRaw G weight)).adjH.length = n := by
  simp [rawGraphTspToGed, graphTspToRaw]

private lemma sum_map_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ k : Fin n, f k.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [List.range_succ, List.sum_append, Fin.sum_univ_castSucc, ih]

private lemma rawGraphTspPenalty_sum_eq {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (weight : Fin n → Fin n → ℕ) :
    ((graphTspToRaw G weight).weight.map List.sum).sum =
      ∑ k : Fin n, ∑ l : Fin n, weight k l := by
  dsimp only [graphTspToRaw]
  rw [List.map_map, Function.comp_def, sum_map_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sum_map_range]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp [k.2, l.2]

private lemma adjGet_cycleGraphAdj {n : ℕ} (i j : Fin n) :
    adjGet ((List.range n).map fun i ↦ (List.range n).map fun j ↦
      decide (i ≠ j) && (decide ((i + 1) % n = j) || decide ((j + 1) % n = i))) i.1 j.1 =
      (decide (i ≠ j) && (decide ((i.1 + 1) % n = j.1) || decide ((j.1 + 1) % n = i.1))) := by
  simp [adjGet, List.getD_eq_getElem?_getD, i.2, j.2, Fin.ext_iff]

private lemma mat4Get_graphTspSubCost {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (weight : Fin n → Fin n → ℕ) (a b c d : Fin n) :
    mat4Get (rawGraphTspToGed (graphTspToRaw G weight)).subCost a.1 b.1 c.1 d.1 = weight c d := by
  have hlen : (graphTspToRaw G weight).adj.length = n := by simp [graphTspToRaw]
  simp only [mat4Get, rawGraphTspToGed, hlen, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range, a.2, b.2, c.2, d.2, Option.map_some, Option.getD_some]
  have hw := matGet_graphTspToRaw G weight c d
  simp only [matGet, List.getD_eq_getElem?_getD] at hw
  exact hw

private lemma rawGraphTsp_comap_equivs {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (weight : Fin n → Fin n → ℕ) :
    let g := rawGraphTspToGed (graphTspToRaw G weight)
    let eG : Fin n ≃ Fin g.adjG.length := finCongr (rawGraphTspToGed_adjG_length G weight).symm
    let eH : Fin n ≃ Fin g.adjH.length := finCongr (rawGraphTspToGed_adjH_length G weight).symm
    g.toGraphG.comap eG = cycleGraph n ∧ g.toGraphH.comap eH = G := by
  intro g eG eH
  have heG_val : ∀ x : Fin n, (eG x).1 = x.1 := fun _ ↦ rfl
  have heH_val : ∀ x : Fin n, (eH x).1 = x.1 := fun _ ↦ rfl
  have _ : NeZero n := ⟨by omega⟩
  have hlen : (graphTspToRaw G weight).adj.length = n := by simp [graphTspToRaw]
  have hadd1 : ∀ x : Fin n, (x + 1).1 = (x.1 + 1) % n := fun x ↦ by
    have h1n : (1 : Fin n).1 = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_add, h1n]
  constructor
  · ext i j
    simp only [SimpleGraph.comap_adj, RawGedInput.toGraphG, heG_val]
    have h1 : adjGet g.adjG i.1 j.1 =
        (decide (i ≠ j) &&
          (decide ((i.1 + 1) % n = j.1) || decide ((j.1 + 1) % n = i.1))) := by
      simpa [g, rawGraphTspToGed, hlen] using adjGet_cycleGraphAdj i j
    have h2 : adjGet g.adjG j.1 i.1 =
        (decide (j ≠ i) &&
          (decide ((j.1 + 1) % n = i.1) || decide ((i.1 + 1) % n = j.1))) := by
      simpa [g, rawGraphTspToGed, hlen] using adjGet_cycleGraphAdj j i
    change (eG i ≠ eG j ∧ (adjGet g.adjG i.1 j.1 = true ∨ adjGet g.adjG j.1 i.1 = true)) ↔
      (cycleGraph n).Adj i j
    rw [h1, h2]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨_, h12⟩ | ⟨_, h21⟩⟩
      · rcases h12 with h | h
        · rw [Fin.ext (h.symm.trans (hadd1 i).symm)]
          exact TauCeti.cycleGraph_adj_add_one hn i
        · have hi : i = j + 1 := Fin.ext (h.symm.trans (hadd1 j).symm)
          rw [hi]
          exact (TauCeti.cycleGraph_adj_add_one hn j).symm
      · rcases h21 with h | h
        · have hi : i = j + 1 := Fin.ext (h.symm.trans (hadd1 j).symm)
          rw [hi]
          exact (TauCeti.cycleGraph_adj_add_one hn j).symm
        · rw [Fin.ext (h.symm.trans (hadd1 i).symm)]
          exact TauCeti.cycleGraph_adj_add_one hn i
    · intro hadj
      refine ⟨eG.injective.ne hadj.ne, Or.inl ⟨hadj.ne, ?_⟩⟩
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
      · left; exact (hadd1 i).symm
      · right; exact (hadd1 j).symm
  · ext i j
    simp only [SimpleGraph.comap_adj, RawGedInput.toGraphH, heH_val]
    have h1 : adjGet g.adjH i.1 j.1 = decide (G.Adj i j) := by
      simpa [g, rawGraphTspToGed] using adjGet_graphTspToRaw G weight i j
    have h2 : adjGet g.adjH j.1 i.1 = decide (G.Adj j i) := by
      simpa [g, rawGraphTspToGed] using adjGet_graphTspToRaw G weight j i
    change (eH i ≠ eH j ∧ (adjGet g.adjH i.1 j.1 = true ∨ adjGet g.adjH j.1 i.1 = true)) ↔
      G.Adj i j
    rw [h1, h2]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · exact h.symm
    · intro hadj
      exact ⟨eH.injective.ne hadj.ne, Or.inl hadj⟩

private lemma graphTspTourWeight_lt_rawPenalty {n : ℕ} (_hn : 3 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (weight : Fin n → Fin n → ℕ)
    (hsymm : ∀ k l, weight k l = weight l k) (φ : Fin n ≃ Fin n) :
    graphTspTourWeight (natGraphTspInstance G weight hsymm) φ <
      (rawGraphTspPenalty (graphTspToRaw G weight) : ℝ≥0) := by
  have hsum_nat :
      ∑ i : Fin n,
          weight (φ i) (φ ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩) ≤
        ((graphTspToRaw G weight).weight.map List.sum).sum := by
    rw [rawGraphTspPenalty_sum_eq]
    calc
      ∑ i : Fin n,
          weight (φ i)
            (φ ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩)
        ≤ ∑ i : Fin n, ∑ l : Fin n, weight (φ i) l := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
      _ = ∑ k : Fin n, ∑ l : Fin n, weight k l :=
            Fintype.sum_equiv φ _ (fun k ↦ ∑ l : Fin n, weight k l) (fun _ ↦ rfl)
  rw [graphTspTourWeight_eq_sum]
  dsimp only [natGraphTspInstance]
  rw [rawGraphTspPenalty_eq]
  have hlt_nat :
      (∑ i : Fin n,
        weight (φ i)
          (φ ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩)) <
        1 + ((graphTspToRaw G weight).weight.map List.sum).sum := by
    omega
  exact_mod_cast hlt_nat

private lemma inducedEditCost_rawGraphTsp_of_tour {n : ℕ} (hn : 3 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (weight : Fin n → Fin n → ℕ)
    (hsymm : ∀ k l, weight k l = weight l k) {φ : Fin n ≃ Fin n}
    (htour : IsHamiltonianTour G φ) :
    let g := rawGraphTspToGed (graphTspToRaw G weight)
    let eG : Fin n ≃ Fin g.adjG.length := finCongr (rawGraphTspToGed_adjG_length G weight).symm
    let eH : Fin n ≃ Fin g.adjH.length := finCongr (rawGraphTspToGed_adjH_length G weight).symm
    inducedEditCost (fun v w ↦ g.toNodeCost (eG v) (eH w)) (g.toEdgeCost.comap eG eH) φ =
      graphTspTourWeight (natGraphTspInstance G weight hsymm) φ := by
  classical
  intro g eG eH
  have heG_val : ∀ x : Fin n, (eG x).1 = x.1 := fun _ ↦ rfl
  have heH_val : ∀ x : Fin n, (eH x).1 = x.1 := fun _ ↦ rfl
  have hlen : (graphTspToRaw G weight).adj.length = n := by simp [graphTspToRaw]
  have _ : NeZero n := ⟨by omega⟩
  obtain ⟨hcomapG, hcomapH⟩ := rawGraphTsp_comap_equivs hn G weight
  have htour' := (isHamiltonianTour_iff G φ).mp htour
  rw [inducedEditCost_eq_add, nodeEditCost_eq_sum, edgeEditCost_eq_sum]
  have hcV0 : ∑ v : Fin n, g.toNodeCost (eG v) (eH (φ v)) = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    have hz : matGet g.cV v.1 (φ v).1 = 0 := by
      simpa [g, rawGraphTspToGed, hlen] using matGet_zeroMat n v.1 (φ v).1
    simp [RawGedInput.toNodeCost, heG_val, heH_val, hz]
  rw [hcV0, zero_add]
  have hadd1 : ∀ x : Fin n, (x + 1).1 = (x.1 + 1) % n := fun x ↦ by
    have h1n : (1 : Fin n).1 = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_add, h1n]
  have hedge_eval : ∀ e ∈ potEdges (Fin n),
      (g.toEdgeCost.comap eG eH).eval e (Sym2.map φ e) =
        if e ∈ (cycleGraph n).edgeFinset then
          Sym2.lift ⟨(natGraphTspInstance G weight hsymm).weight,
            (natGraphTspInstance G weight hsymm).weight_symm⟩ (Sym2.map φ e)
        else 0 := by
    intro e _
    by_cases hmem : e ∈ (cycleGraph n).edgeSet
    · have hmem' : e ∈ (cycleGraph n).edgeFinset := SimpleGraph.mem_edgeFinset.mpr hmem
      simp only [hmem', ↓reduceIte]
      have heG : e ∈ (g.toGraphG.comap eG).edgeSet := by rw [hcomapG]; exact hmem
      have he_H : Sym2.map φ e ∈ G.edgeSet := by
        refine Sym2.ind (fun u v huv ↦ ?_) e hmem
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with h | h
        · dsimp only at h; subst h
          have hsucc : u + 1 =
              ⟨(u.1 + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) u.2)⟩ :=
            Fin.ext (hadd1 u)
          rw [hsucc]; exact htour' u
        · dsimp only at h; subst h
          have hsucc : v + 1 =
              ⟨(v.1 + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) v.2)⟩ :=
            Fin.ext (hadd1 v)
          rw [hsucc]; exact (htour' v).symm
      have hfH : Sym2.map φ e ∈ (g.toGraphH.comap eH).edgeSet := by rw [hcomapH]; exact he_H
      rw [(g.toEdgeCost.comap eG eH).eval_of_mem_of_mem heG hfH]
      refine Sym2.ind (fun a b ↦ ?_) e
      simp only [EdgeEditCost.comap_sub, Sym2.map_mk, RawGedInput.toEdgeCost, Sym2.lift₂_mk,
        Sym2.lift_mk, natGraphTspInstance, heG_val, heH_val]
      have hminG : min a.1 b.1 < n := lt_of_le_of_lt (min_le_left _ _) a.2
      have hmaxG : max a.1 b.1 < n := max_lt a.2 b.2
      have hminH : min (φ a).1 (φ b).1 < n := lt_of_le_of_lt (min_le_left _ _) (φ a).2
      have hmaxH : max (φ a).1 (φ b).1 < n := max_lt (φ a).2 (φ b).2
      have hsub := mat4Get_graphTspSubCost G weight ⟨min a.1 b.1, hminG⟩ ⟨max a.1 b.1, hmaxG⟩
        ⟨min (φ a).1 (φ b).1, hminH⟩ ⟨max (φ a).1 (φ b).1, hmaxH⟩
      change ↑(mat4Get g.subCost (min a.1 b.1) (max a.1 b.1)
          (min (φ a).1 (φ b).1) (max (φ a).1 (φ b).1)) = (weight (φ a) (φ b) : ℝ≥0)
      rw [hsub]
      rcases le_total (φ a).1 (φ b).1 with hle | hge
      · simp [Nat.min_eq_left hle, Nat.max_eq_right hle]
      · simp [Nat.min_eq_right hge, Nat.max_eq_left hge, hsymm (φ a) (φ b)]
    · have hmem' : e ∉ (cycleGraph n).edgeFinset := by rwa [SimpleGraph.mem_edgeFinset]
      simp only [hmem', ↓reduceIte]
      have heG : e ∉ (g.toGraphG.comap eG).edgeSet := by rw [hcomapG]; exact hmem
      by_cases hfH : Sym2.map φ e ∈ (g.toGraphH.comap eH).edgeSet
      · rw [(g.toEdgeCost.comap eG eH).eval_of_notMem_of_mem heG hfH]
        refine Sym2.ind (fun a b ↦ ?_) e
        simp only [EdgeEditCost.comap_ins, Sym2.map_mk, RawGedInput.toEdgeCost, Sym2.lift_mk,
          heH_val]
        have hins : matGet g.insCost (min (φ a).1 (φ b).1) (max (φ a).1 (φ b).1) = 0 := by
          simpa [g, rawGraphTspToGed, hlen] using
            matGet_zeroMat n (min (φ a).1 (φ b).1) (max (φ a).1 (φ b).1)
        simp [hins]
      · exact (g.toEdgeCost.comap eG eH).eval_of_notMem_of_notMem heG hfH
  let nextIdx : Fin n → Fin n := fun i ↦
    ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩
  have hfilt : (potEdges (Fin n)).filter (fun e ↦ e ∈ (cycleGraph n).edgeFinset) =
      Finset.univ.image (fun i : Fin n ↦ s(i, nextIdx i)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, mem_potEdges_iff,
      SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨_, he⟩
      refine Sym2.ind (fun u v huv ↦ ?_) e he
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with h | h
      · dsimp only at h; refine ⟨u, ?_⟩
        have hsucc : u + 1 = nextIdx u := Fin.ext (hadd1 u)
        rw [← hsucc, h]
      · dsimp only at h; refine ⟨v, ?_⟩
        have hsucc : v + 1 = nextIdx v := Fin.ext (hadd1 v)
        rw [← hsucc, h, Sym2.eq_swap]
    · rintro ⟨i, rfl⟩
      have hsucc : i + 1 = nextIdx i := Fin.ext (hadd1 i)
      have hadj : (cycleGraph n).Adj i (i + 1) := TauCeti.cycleGraph_adj_add_one hn i
      rw [← hsucc]
      exact ⟨by simp [hadj.ne], hadj⟩
  have hinj : Function.Injective (fun i : Fin n ↦ s(i, nextIdx i)) := by
    intro i j hEq
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · exfalso
      have hv1 : i.1 = (j.1 + 1) % n := congrArg Fin.val h1
      have hv2 : (i.1 + 1) % n = j.1 := congrArg Fin.val h2
      by_cases hi : i.1 + 1 < n <;> by_cases hj : j.1 + 1 < n
      · rw [Nat.mod_eq_of_lt hi] at hv2; rw [Nat.mod_eq_of_lt hj] at hv1; omega
      · have hjeq : j.1 + 1 = n := by omega
        rw [Nat.mod_eq_of_lt hi] at hv2; rw [hjeq, Nat.mod_self] at hv1; omega
      · have hieq : i.1 + 1 = n := by omega
        rw [hieq, Nat.mod_self] at hv2; rw [Nat.mod_eq_of_lt hj] at hv1; omega
      · have hieq : i.1 + 1 = n := by omega
        have hjeq : j.1 + 1 = n := by omega
        rw [hieq, Nat.mod_self] at hv2; rw [hjeq, Nat.mod_self] at hv1; omega
  rw [Finset.sum_congr rfl hedge_eval, ← Finset.sum_filter, hfilt,
    Finset.sum_image (fun a _ b _ h ↦ hinj h), graphTspTourWeight_eq_sum]
  rfl

private lemma rawPenalty_le_inducedEditCost_rawGraphTsp_of_not_tour {n : ℕ} (hn : 3 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (weight : Fin n → Fin n → ℕ)
    {φ : Fin n ≃ Fin n} (hnot : ¬ IsHamiltonianTour G φ) :
    let g := rawGraphTspToGed (graphTspToRaw G weight)
    let eG : Fin n ≃ Fin g.adjG.length := finCongr (rawGraphTspToGed_adjG_length G weight).symm
    let eH : Fin n ≃ Fin g.adjH.length := finCongr (rawGraphTspToGed_adjH_length G weight).symm
    (rawGraphTspPenalty (graphTspToRaw G weight) : ℝ≥0) ≤
      inducedEditCost (fun v w ↦ g.toNodeCost (eG v) (eH w)) (g.toEdgeCost.comap eG eH) φ := by
  classical
  intro g eG eH
  have heG_val : ∀ x : Fin n, (eG x).1 = x.1 := fun _ ↦ rfl
  have _ : NeZero n := ⟨by omega⟩
  obtain ⟨hcomapG, hcomapH⟩ := rawGraphTsp_comap_equivs hn G weight
  rw [isHamiltonianTour_iff] at hnot
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  let j : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩
  let e₀ : Sym2 (Fin n) := s(i, j)
  have he₀_pot : e₀ ∈ potEdges (Fin n) := by
    rw [mem_potEdges_iff]
    change i ≠ j
    intro hEq
    have hval := congrArg Fin.val hEq
    change i.1 = (i.1 + 1) % n at hval
    by_cases hlt : i.1 + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have hieq : i.1 + 1 = n := by omega
      rw [hieq, Nat.mod_self] at hval; omega
  have he₀_cycle : e₀ ∈ (cycleGraph n).edgeSet := by
    have hadd1 : (i + 1).1 = (i.1 + 1) % n := by
      have h1n : (1 : Fin n).1 = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
      rw [Fin.val_add, h1n]
    have hsucc : i + 1 = j := Fin.ext hadd1
    dsimp only [e₀]
    rw [← hsucc]
    exact TauCeti.cycleGraph_adj_add_one hn i
  have he₀_G : e₀ ∈ (g.toGraphG.comap eG).edgeSet := by rw [hcomapG]; exact he₀_cycle
  have he₀_notH : Sym2.map φ e₀ ∉ (g.toGraphH.comap eH).edgeSet := by rw [hcomapH]; exact hi
  have heval : (g.toEdgeCost.comap eG eH).eval e₀ (Sym2.map φ e₀) =
      (rawGraphTspPenalty (graphTspToRaw G weight) : ℝ≥0) := by
    rw [(g.toEdgeCost.comap eG eH).eval_of_mem_of_notMem he₀_G he₀_notH]
    dsimp only [e₀]
    simp only [EdgeEditCost.comap_del, Sym2.map_mk, RawGedInput.toEdgeCost, Sym2.lift_mk,
      heG_val]
    have hlen : (graphTspToRaw G weight).adj.length = n := by simp [graphTspToRaw]
    have hmin : min i.1 j.1 < n := lt_of_le_of_lt (min_le_left _ _) i.2
    have hmax : max i.1 j.1 < n := max_lt i.2 j.2
    have hdel : matGet g.delCost (min i.1 j.1) (max i.1 j.1) =
        rawGraphTspPenalty (graphTspToRaw G weight) := by
      simp [g, rawGraphTspToGed, matGet, List.getD_eq_getElem?_getD, hlen, hmin, hmax,
        rawGraphTspPenalty_eq]
    rw [hdel]
  rw [inducedEditCost_eq_add, nodeEditCost_eq_sum, edgeEditCost_eq_sum]
  calc
    (rawGraphTspPenalty (graphTspToRaw G weight) : ℝ≥0)
      = (g.toEdgeCost.comap eG eH).eval e₀ (Sym2.map φ e₀) := heval.symm
    _ ≤ ∑ e ∈ potEdges (Fin n), (g.toEdgeCost.comap eG eH).eval e (Sym2.map φ e) :=
        Finset.single_le_sum
          (f := fun e ↦ (g.toEdgeCost.comap eG eH).eval e (Sym2.map φ e))
          (fun _ _ ↦ bot_le) he₀_pot
    _ ≤ (∑ v : Fin n, g.toNodeCost (eG v) (eH (φ v))) +
          ∑ e ∈ potEdges (Fin n), (g.toEdgeCost.comap eG eH).eval e (Sym2.map φ e) :=
        le_add_self

/-- **Semantic Hamiltonicity Characterization for Polynomial-Time TSP Reduction
(`main.tex:156, 679-683`)**: for `n ≥ 3`, decoding the polynomial-time machine output
`rawGraphTspToGed (graphTspToRaw G weight)` has GED strictly below `rawGraphTspPenalty` iff `G`
admits a Hamiltonian cycle. -/
theorem ged_rawGraphTspToGed_lt_penalty_iff {n : ℕ} (hn : 3 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (weight : Fin n → Fin n → ℕ)
    (hsymm : ∀ k l, weight k l = weight l k) :
    let g := rawGraphTspToGed (graphTspToRaw G weight)
    ged g.toGraphG g.toGraphH g.toNodeCost g.toEdgeCost <
        (rawGraphTspPenalty (graphTspToRaw G weight) : ℝ≥0) ↔
      ∃ φ : Fin n ≃ Fin n, IsHamiltonianTour G φ := by
  intro g
  let eG : Fin n ≃ Fin g.adjG.length :=
    finCongr (rawGraphTspToGed_adjG_length G weight).symm
  let eH : Fin n ≃ Fin g.adjH.length :=
    finCongr (rawGraphTspToGed_adjH_length G weight).symm
  rw [← ged_comap_equiv g.toNodeCost g.toEdgeCost eG eH]
  constructor
  · intro hlt
    obtain ⟨φ, hφ⟩ := exists_optimal_nodeMap
      (G := g.toGraphG.comap eG) (H := g.toGraphH.comap eH)
      (fun v w ↦ g.toNodeCost (eG v) (eH w)) (g.toEdgeCost.comap eG eH) rfl
    by_contra hnone
    have hnot : ¬ IsHamiltonianTour G φ := fun ht ↦ hnone ⟨φ, ht⟩
    have hge := rawPenalty_le_inducedEditCost_rawGraphTsp_of_not_tour hn G weight hnot
    dsimp only at hge hφ
    rw [hφ] at hge
    exact not_le_of_gt hlt hge
  · rintro ⟨φ, hφ⟩
    calc
      ged (g.toGraphG.comap eG) (g.toGraphH.comap eH)
          (fun v w ↦ g.toNodeCost (eG v) (eH w)) (g.toEdgeCost.comap eG eH)
        ≤ inducedEditCost (fun v w ↦ g.toNodeCost (eG v) (eH w))
            (g.toEdgeCost.comap eG eH) φ := ged_le_inducedEditCost _ _ φ
      _ = graphTspTourWeight (natGraphTspInstance G weight hsymm) φ :=
            inducedEditCost_rawGraphTsp_of_tour hn G weight hsymm hφ
      _ < (rawGraphTspPenalty (graphTspToRaw G weight) : ℝ≥0) :=
            graphTspTourWeight_lt_rawPenalty hn G weight hsymm φ

/-- **Semantic Equivalence for Polynomial-Time Arbitrary-Graph TSP Reduction
(`main.tex:156, 679-683`)**: for `n ≥ 3` and any Hamiltonian `ℕ`-weighted graph `(G, weight)`,
decoding `rawGraphTspToGed (graphTspToRaw G weight)` has GED equal to `graphTspOpt`. -/
theorem ged_rawGraphTspToGed_eq_opt {n : ℕ} (hn : 3 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (weight : Fin n → Fin n → ℕ)
    (hsymm : ∀ k l, weight k l = weight l k)
    (hham : ∃ φ : Fin n ≃ Fin n, IsHamiltonianTour G φ) :
    let g := rawGraphTspToGed (graphTspToRaw G weight)
    (ged g.toGraphG g.toGraphH g.toNodeCost g.toEdgeCost : WithTop ℝ≥0) =
      graphTspOpt n (natGraphTspInstance G weight hsymm) := by
  intro g
  obtain ⟨φ₀, hφ₀⟩ := hham
  let _ : Nonempty {φ : Fin n ≃ Fin n // IsHamiltonianTour G φ} := ⟨⟨φ₀, hφ₀⟩⟩
  let eG : Fin n ≃ Fin g.adjG.length :=
    finCongr (rawGraphTspToGed_adjG_length G weight).symm
  let eH : Fin n ≃ Fin g.adjH.length :=
    finCongr (rawGraphTspToGed_adjH_length G weight).symm
  have hged_lt :
      ged (g.toGraphG.comap eG) (g.toGraphH.comap eH)
          (fun v w ↦ g.toNodeCost (eG v) (eH w)) (g.toEdgeCost.comap eG eH) <
        (rawGraphTspPenalty (graphTspToRaw G weight) : ℝ≥0) := by
    rw [ged_comap_equiv g.toNodeCost g.toEdgeCost eG eH]
    exact (ged_rawGraphTspToGed_lt_penalty_iff hn G weight hsymm).mpr ⟨φ₀, hφ₀⟩
  rw [← ged_comap_equiv g.toNodeCost g.toEdgeCost eG eH]
  have hle_opt :
      (ged (g.toGraphG.comap eG) (g.toGraphH.comap eH)
          (fun v w ↦ g.toNodeCost (eG v) (eH w)) (g.toEdgeCost.comap eG eH) : WithTop ℝ≥0) ≤
        graphTspOpt n (natGraphTspInstance G weight hsymm) := by
    rw [graphTspOpt_eq_iInf]
    refine le_iInf fun φ ↦ ?_
    rw [WithTop.coe_le_coe, ← inducedEditCost_rawGraphTsp_of_tour hn G weight hsymm φ.2]
    exact ged_le_inducedEditCost _ _ φ.1
  have hopt_le :
      graphTspOpt n (natGraphTspInstance G weight hsymm) ≤
        (ged (g.toGraphG.comap eG) (g.toGraphH.comap eH)
          (fun v w ↦ g.toNodeCost (eG v) (eH w)) (g.toEdgeCost.comap eG eH) : WithTop ℝ≥0) := by
    obtain ⟨φ, hφ⟩ := exists_optimal_nodeMap
      (G := g.toGraphG.comap eG) (H := g.toGraphH.comap eH)
      (fun v w ↦ g.toNodeCost (eG v) (eH w)) (g.toEdgeCost.comap eG eH) rfl
    have htour : IsHamiltonianTour G φ := by
      by_contra hnot
      have hge := rawPenalty_le_inducedEditCost_rawGraphTsp_of_not_tour hn G weight hnot
      dsimp only at hge hφ
      rw [hφ] at hge
      exact not_le_of_gt hged_lt hge
    rw [← hφ, inducedEditCost_rawGraphTsp_of_tour hn G weight hsymm htour, graphTspOpt_eq_iInf]
    exact iInf_le (fun ψ : {ψ : Fin n ≃ Fin n // IsHamiltonianTour G ψ} ↦
      (graphTspTourWeight (natGraphTspInstance G weight hsymm) ψ.1 : WithTop ℝ≥0)) ⟨φ, htour⟩
  exact le_antisymm hle_opt hopt_le

end SemanticBridge

end Papers.arxiv_2608_04583
