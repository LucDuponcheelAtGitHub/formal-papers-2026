module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixin Cao, Peng Li, "Cluster Vertex
   Deletion on Chordal Graphs", arXiv:2604.20457, https://arxiv.org/abs/2604.20457. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20457.ChordalPEO
public import Papers.arxiv_2604_20457.CliqueTreeAlg
public import Papers.arxiv_2604_20457.Defs
public import Papers.arxiv_2604_20457.MaxFlowPolyTime

import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
import Papers.arxiv_2604_20457.ChordalDP
import Papers.arxiv_2604_20457.ClosureMinCut

/-!
# Executable Bottom-Up Clique-Tree Dynamic Program for Chordal CVD

This module implements the bottom-up dynamic program `runCliqueTreeDP` on a rooted clique tree
`ct : CliqueTreeData` with scaled integer vertex weights `wInt : List ℤ`, solving each
supermodular subproblem `(K, Q, v)` in Equation (2) via `edmondsKarpMinCut` on the bipartite
project-selection network `buildClosureCapTable` (matching `closureNetwork`).

## Main definitions

* `walkUp`, `isAnc`, `parentBagBits`, `isChildBool`, `childrenSum`, `nodeSurplus`, `weightBound`.
* `closureUList`, `closureFList`, `buildClosureCapTable`, `dpCandidate`, `dpBestForQ`,
  `dpNodeStep`, `runCliqueTreeDP`.

## Main results

* `isAnc_iff`: `isAnc` decides the exact ancestor relation in `treeOfParents`.
* `runCliqueTreeDP_spec`: for any valid chordal graph adjacency matrix, rooted junction tree
  `ct` with valid parent pointers, and integer weights `wInt`, `runCliqueTreeDP ct wInt` outputs
  at root `0` an optimal cluster subgraph `S₀` achieving `maxClusterWeight` under `wInt`.
-/

public section

namespace Papers.arxiv_2604_20457

open SimpleGraph

section ExecutableDP

/-- Single upward parent-pointer step stopping once node `K` is reached. -/
@[expose] def walkUp (parents : List (Option ℕ)) (K : ℕ) (o : Option ℕ) : Option ℕ :=
  o.elim none fun x ↦ if x == K then some K else parents.getD x none

/-- Boolean test checking whether `K` is an ancestor of `Q` in the parent-pointer tree. -/
@[expose] def isAnc (parents : List (Option ℕ)) (K Q : ℕ) : Bool :=
  ((walkUp parents K)^[parents.length] (some Q)).isSome

/-- Bit-vector of the parent bag `P(K)` in `ct` (empty list at the root). -/
@[expose] def parentBagBits (ct : CliqueTreeData) (K : ℕ) : List Bool :=
  (ct.parents.getD K none).elim [] fun p ↦ ct.bags.getD p []

/-- Boolean test checking whether `Z` is a child of `M` in the parent-pointer tree. -/
@[expose] def isChildBool (parents : List (Option ℕ)) (M Z : ℕ) : Bool :=
  (parents.getD Z none).elim false fun p ↦ p == M

/-- Sum of DP values over all children of node `M`. -/
@[expose] def childrenSum (parents : List (Option ℕ)) (dpVal : List ℕ) (M : ℕ) : ℕ :=
  ((List.range parents.length).map fun Z ↦
    if isChildBool parents M Z then dpVal.getD Z 0 else 0).sum

/-- Child surplus `Δ_M = dpVal[M] - ∑_{Z child of M} dpVal[Z]`. -/
@[expose] def nodeSurplus (parents : List (Option ℕ)) (dpVal : List ℕ) (M : ℕ) : ℕ :=
  dpVal.getD M 0 - childrenSum parents dpVal M

/-- Sum of absolute integer weights `∑_v |wInt[v]|`, giving a universal upper bound on DP values. -/
@[expose] def weightBound (wInt : List ℤ) : ℕ :=
  (wInt.map Int.natAbs).sum

/-- Ordered list of ground items `U = (Q \ P(K)) \ {v}` for a DP subproblem `(K, Q, v)`. -/
@[expose] def closureUList (ct : CliqueTreeData) (n K Q v : ℕ) : List ℕ :=
  let bagQ := ct.bags.getD Q []
  let pBagK := parentBagBits ct K
  (List.range n).filter fun u ↦ bagQ.getD u false && !pBagK.getD u false && !(u == v)

/-- Ordered list of penalty nodes `F = {M ∈ T_K \ {K} | v ∉ bag M}` for `(K, v)`. -/
@[expose] def closureFList (ct : CliqueTreeData) (K v : ℕ) : List ℕ :=
  (List.range ct.parents.length).filter fun M ↦
    isAnc ct.parents K M && !(M == K) && !(ct.bags.getD M []).getD v false

/-- Explicit `(2 + |U| + |F|) × (2 + |U| + |F|)` capacity matrix matching `closureNetwork`. -/
@[expose] def buildClosureCapTable (ct : CliqueTreeData) (wInt : List ℤ) (dpVal : List ℕ)
    (K Q v : ℕ) : List (List ℕ) :=
  let uList := closureUList ct wInt.length K Q v
  let fList := closureFList ct K v
  let kU := uList.length
  let kF := fList.length
  let tot := 2 + kU + kF
  let bigCap := 1 + (uList.map fun u ↦ (wInt.getD u 0).toNat).sum
  (List.range tot).map fun a ↦
    (List.range tot).map fun b ↦
      if a == 0 && decide (2 ≤ b) && decide (b < 2 + kU) then
        (wInt.getD (uList.getD (b - 2) 0) 0).toNat
      else if decide (2 ≤ a) && decide (a < 2 + kU) && decide (2 + kU ≤ b) then
        if (ct.bags.getD (fList.getD (b - (2 + kU)) 0) []).getD (uList.getD (a - 2) 0) false then
          bigCap
        else 0
      else if decide (2 + kU ≤ a) && b == 1 then
        nodeSurplus ct.parents dpVal (fList.getD (a - (2 + kU)) 0)
      else 0

/-- Solve the subproblem `(K, Q, v)` via `edmondsKarpMinCut` and reconstruct the candidate value
and cluster subgraph bit-vector `(candVal, candSol)`. -/
@[expose] def dpCandidate (ct : CliqueTreeData) (wInt : List ℤ) (dpVal : List ℕ)
    (dpSol : List (List Bool)) (K Q v : ℕ) : ℕ × List Bool :=
  let n := wInt.length
  let m := ct.parents.length
  let uList := closureUList ct n K Q v
  let capTable := buildClosureCapTable ct wInt dpVal K Q v
  let cutBits := edmondsKarpMinCut capTable
  let cBits : List Bool := (List.range n).map fun x ↦
    (x == v) || (List.range uList.length).any fun i ↦
      (uList.getD i 0 == x) && decide (0 < wInt.getD x 0) && cutBits.getD (2 + i) false
  let survList : List ℕ := (List.range m).filter fun Z ↦
    isAnc ct.parents K Z && !(Z == K) &&
      !((List.range n).any fun x ↦ (ct.bags.getD Z []).getD x false && cBits.getD x false) &&
      ((List.range n).any fun x ↦ (parentBagBits ct Z).getD x false && cBits.getD x false)
  let cWeight : ℤ :=
    ((List.range n).map fun x ↦ if cBits.getD x false then wInt.getD x 0 else 0).sum
  let survWeight : ℕ := (survList.map fun Z ↦ dpVal.getD Z 0).sum
  let candVal : ℕ := natMin (weightBound wInt) (cWeight + (survWeight : ℤ)).toNat
  let candSol : List Bool := (List.range n).map fun x ↦
    cBits.getD x false || survList.any fun Z ↦ (dpSol.getD Z []).getD x false
  (candVal, candSol)

/-- Maximize `dpCandidate` over all `v ∈ (Q ∩ K) \ P(K)` for a fixed descendant bag `Q`. -/
@[expose] def dpBestForQ (ct : CliqueTreeData) (wInt : List ℤ) (dpVal : List ℕ)
    (dpSol : List (List Bool)) (K Q : ℕ) (init : ℕ × List Bool) : ℕ × List Bool :=
  let bagK := ct.bags.getD K []
  let bagQ := ct.bags.getD Q []
  let pBagK := parentBagBits ct K
  (List.range wInt.length).foldl (fun acc v ↦
    if bagQ.getD v false && bagK.getD v false && !pBagK.getD v false then
      let cand := dpCandidate ct wInt dpVal dpSol K Q v
      if acc.1 < cand.1 then cand else acc
    else acc) init

/-- Bottom-up DP transition updating `(dpVal[K], dpSol[K])` at node `K`. -/
@[expose] def dpNodeStep (ct : CliqueTreeData) (wInt : List ℤ)
    (st : List ℕ × List (List Bool)) (K : ℕ) : List ℕ × List (List Bool) :=
  let n := wInt.length
  let m := ct.parents.length
  let dpVal := st.1
  let dpSol := st.2
  let chList := (List.range m).filter fun Z ↦ isChildBool ct.parents K Z
  let val0 := natMin (weightBound wInt) ((chList.map fun Z ↦ dpVal.getD Z 0).sum)
  let sol0 := (List.range n).map fun x ↦
    chList.any fun Z ↦ (dpSol.getD Z []).getD x false
  let best := (List.range m).foldl (fun acc Q ↦
    if isAnc ct.parents K Q then
      dpBestForQ ct wInt dpVal dpSol K Q acc
    else acc) (val0, sol0)
  (listSet dpVal K best.1, listSet dpSol K best.2)

/-- Full bottom-up clique-tree dynamic program processing nodes in reverse order `m - 1, ..., 0`. -/
@[expose] def runCliqueTreeDP (ct : CliqueTreeData) (wInt : List ℤ) : List ℕ × List (List Bool) :=
  let n := wInt.length
  let m := ct.parents.length
  let init : List ℕ × List (List Bool) :=
    (List.replicate m 0, List.replicate m (List.replicate n false))
  (List.range m).reverse.foldl (dpNodeStep ct wInt) init

end ExecutableDP

section CorrectnessProof

private lemma walkUp_none (parents : List (Option ℕ)) (K t : ℕ) :
    (walkUp parents K)^[t] none = none := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, walkUp, Option.elim_none, ih]

private lemma walkUp_self (parents : List (Option ℕ)) (K t : ℕ) :
    (walkUp parents K)^[t] (some K) = some K := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, walkUp]; simp [ih]

private lemma isAnc_aux {parents : List (Option ℕ)} (hpar : IsValidParentList parents)
    (K : Fin parents.length) :
    ∀ (Q : Fin parents.length) (t : ℕ), Q.1 + 1 ≤ t →
      (((walkUp parents K.1)^[t] (some Q.1)).isSome = true ↔
        (treeOfParents_isTree hpar).IsAncestor ⟨0, hpar.pos⟩ K Q) := by
  intro Q
  induction hq : Q.1 using Nat.strong_induction_on generalizing Q with
  | _ q ih =>
    intro t ht
    let hT := treeOfParents_isTree hpar
    by_cases hQK : Q = K
    · subst hQK
      rw [← hq, walkUp_self]
      simp
    · have hQK_val : Q.1 ≠ K.1 := fun h ↦ hQK (Fin.ext h)
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      rw [← hq, Function.iterate_succ_apply]
      have hstep : walkUp parents K.1 (some Q.1) = parents.getD Q.1 none := by
        simp [walkUp, hQK_val]
      rw [hstep]
      by_cases hQ0 : Q.1 = 0
      · have hQ_eq : Q = ⟨0, hpar.pos⟩ := Fin.ext hQ0
        rw [hQ0, hpar.root_none, walkUp_none]
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
        intro hanc
        exact hQK (hT.isAncestor_antisymm (hQ_eq ▸ hT.isAncestor_root ⟨0, hpar.pos⟩ K) hanc)
      · have hpos : 0 < Q.1 := Nat.pos_of_ne_zero hQ0
        obtain ⟨p, hp_lt, hp_eq⟩ := hpar.parent_lt Q.1 hpos Q.2
        have hQne0 : Q ≠ ⟨0, hpar.pos⟩ := fun h ↦ hQ0 (congrArg Fin.val h)
        obtain ⟨hp_len, htp⟩ := treeOfParents_treeParent hpar hQne0 hp_eq
        rw [hp_eq, ih p (by omega) ⟨p, hp_len⟩ rfl t' (by omega)]
        rw [hT.isAncestor_iff_eq_or_isAncestor_treeParent hQne0, htp]
        simp [Ne.symm hQK]

/-- `isAnc` decides the exact ancestor relation in `treeOfParents`. -/
theorem isAnc_iff {parents : List (Option ℕ)} (hpar : IsValidParentList parents)
    (K Q : Fin parents.length) :
    isAnc parents K.1 Q.1 = true ↔
      (treeOfParents_isTree hpar).IsAncestor ⟨0, hpar.pos⟩ K Q :=
  isAnc_aux hpar K Q parents.length (by omega)

/-- Strict descendants in `treeOfParents` have strictly larger indices. -/
private lemma lt_of_isAncestor_ne {parents : List (Option ℕ)} (hpar : IsValidParentList parents)
    {K Q : Fin parents.length}
    (hanc : (treeOfParents_isTree hpar).IsAncestor ⟨0, hpar.pos⟩ K Q) (hne : K ≠ Q) :
    K.1 < Q.1 := by
  induction hq : Q.1 using Nat.strong_induction_on generalizing Q with
  | _ q ih =>
    let hT := treeOfParents_isTree hpar
    have hQne0 : Q ≠ ⟨0, hpar.pos⟩ := by
      intro h; subst h
      exact hne (hT.isAncestor_antisymm hanc (hT.isAncestor_root _ K))
    have hpos : 0 < Q.1 := by
      by_contra h0; exact hQne0 (Fin.ext (by dsimp; omega))
    obtain ⟨p, hp_lt, hp_eq⟩ := hpar.parent_lt Q.1 hpos Q.2
    obtain ⟨hp_len, htp⟩ := treeOfParents_treeParent hpar hQne0 hp_eq
    have hKp : hT.IsAncestor ⟨0, hpar.pos⟩ K ⟨p, hp_len⟩ := by
      rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hQne0).mp hanc with rfl | h
      · exact (hne rfl).elim
      · rwa [htp] at h
    by_cases hKeqp : K = ⟨p, hp_len⟩
    · subst hKeqp; exact hq ▸ hp_lt
    · have hKp_lt : K.1 < p := ih p (by omega) hKp hKeqp rfl
      omega

/-- `isChildBool` decides the exact child relation in `treeOfParents`. -/
private lemma isChildBool_iff {parents : List (Option ℕ)} (hpar : IsValidParentList parents)
    (M Z : Fin parents.length) :
    isChildBool parents M.1 Z.1 = true ↔
      (treeOfParents_isTree hpar).IsChild ⟨0, hpar.pos⟩ M Z := by
  let hT := treeOfParents_isTree hpar
  unfold isChildBool
  cases hp : parents.getD Z.1 none with
  | none =>
    simp only [Option.elim_none, Bool.false_eq_true, false_iff]
    intro hch
    have hZne0 : Z ≠ ⟨0, hpar.pos⟩ := hch.ne_root
    have hpos : 0 < Z.1 := by by_contra h0; exact hZne0 (Fin.ext (by dsimp; omega))
    obtain ⟨p, _, hp_eq⟩ := hpar.parent_lt Z.1 hpos Z.2
    rw [hp] at hp_eq; cases hp_eq
  | some p =>
    simp only [Option.elim_some, beq_iff_eq]
    have hZne0 : Z ≠ ⟨0, hpar.pos⟩ := by
      intro h; subst h; rw [hpar.root_none] at hp; cases hp
    obtain ⟨hp_len, htp⟩ := treeOfParents_treeParent hpar hZne0 hp
    constructor
    · intro hpM
      have hMp : M = ⟨p, hp_len⟩ := Fin.ext hpM.symm
      rw [hMp, ← htp]
      exact hT.isChild_treeParent hZne0
    · intro hch
      have hM_tp : hT.treeParent ⟨0, hpar.pos⟩ Z = M := hT.isAncestor_treeParent_of_isChild hch
      have heq : (⟨p, hp_len⟩ : Fin parents.length) = M := htp.symm.trans hM_tp
      exact congrArg Fin.val heq

private lemma isMinCut_cast {m₁ m₂ : ℕ} (h : m₁ = m₂)
    {N₁ : Cslib.Algorithms.Lean.MaxFlow.Network (Fin m₁)}
    {N₂ : Cslib.Algorithms.Lean.MaxFlow.Network (Fin m₂)}
    (hs : N₁.s.1 = N₂.s.1) (ht : N₁.t.1 = N₂.t.1)
    (hcap : ∀ a b : Fin m₁, N₁.cap a b = N₂.cap (a.cast h) (b.cast h))
    {A₁ : Finset (Fin m₁)} (hmin : N₁.IsMinCut A₁) :
    N₂.IsMinCut (A₁.map ⟨Fin.cast h, Fin.cast_injective h⟩) := by
  subst h
  have hN : N₁ = N₂ := by
    cases N₁; cases N₂
    congr 1
    · funext a b; exact hcap a b
    · exact Fin.ext hs
    · exact Fin.ext ht
  subst hN
  convert hmin using 1
  ext x; simp

private lemma list_sum_map_range {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, ih, Fin.sum_univ_castSucc]
    rfl

private lemma list_sum_filter_range {α : Type*} [AddCommMonoid α] (n : ℕ) (p : ℕ → Bool)
    (f : ℕ → α) :
    (((List.range n).filter p).map f).sum =
      ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i ↦ p i.1 = true), f i.1 := by
  rw [Finset.sum_filter]
  have h1 : (((List.range n).filter p).map f).sum =
      ((List.range n).map fun i ↦ if p i = true then f i else 0).sum := by
    induction List.range n with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons, List.map_cons]
      cases hp : p x <;> simp [ih]
  rw [h1, list_sum_map_range]

private lemma finset_sum_int_le_weightBound (wInt : List ℤ) (S : Finset (Fin wInt.length)) :
    (∑ u ∈ S, wInt.getD u.1 0) ≤ (weightBound wInt : ℤ) := by
  have h1 : (∑ u ∈ S, wInt.getD u.1 0) ≤ ∑ u ∈ S, ((wInt.getD u.1 0).natAbs : ℤ) :=
    Finset.sum_le_sum fun u _ ↦ Int.le_natAbs
  have h2 : ∑ u ∈ S, ((wInt.getD u.1 0).natAbs : ℤ) ≤
      ∑ u : Fin wInt.length, ((wInt.getD u.1 0).natAbs : ℤ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ Nat.cast_nonneg _
  have h3 : (weightBound wInt : ℤ) = ∑ u : Fin wInt.length, ((wInt.getD u.1 0).natAbs : ℤ) := by
    unfold weightBound
    rw [Nat.cast_list_sum, List.map_map]
    have hmap : wInt.map (Nat.cast ∘ Int.natAbs) =
        (List.range wInt.length).map fun i ↦ ((wInt.getD i 0).natAbs : ℤ) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        have hi : i < wInt.length := by simpa using hi1
        simp [List.getD_eq_getElem?_getD, hi]
    rw [hmap, list_sum_map_range]
  linarith

/-- Helper invariant for the bottom-up clique-tree DP at threshold `t`: every node `K ≥ t` has
exact integer DP value and a witnessing feasible cluster subgraph of `G_K`. -/
private def DPTableInv {adj : List (List Bool)} {ct : CliqueTreeData}
    (hpar : IsValidParentList ct.parents)
    (hJT : (graphOfAdj adj).IsJunctionTree (treeOfParents ct.parents)
      (fun i : Fin ct.parents.length ↦
        {v : Fin adj.length | (ct.bags.getD i.1 []).getD v.1 false = true}))
    (wInt : List ℤ) (t : ℕ) (st : List ℕ × List (List Bool)) : Prop :=
  let G := graphOfAdj adj
  let m := ct.parents.length
  let R : Fin m := ⟨0, hpar.pos⟩
  let wQ : Fin adj.length → ℚ := fun v ↦ (wInt.getD v.1 0 : ℚ)
  st.1.length = m ∧ st.2.length = m ∧
  ∀ K : Fin m, t ≤ K.1 →
    (st.1.getD K.1 0 : ℚ) = subVal hJT wQ R K ∧
    let S : Finset (Fin adj.length) :=
      Finset.univ.filter fun u ↦ (st.2.getD K.1 []).getD u.1 false = true
    S ⊆ subVerts hJT R K ∧ IsClusterSolution G S ∧ setWeight wQ S = (st.1.getD K.1 0 : ℚ)

private lemma dpCandidate_spec {adj : List (List Bool)} {ct : CliqueTreeData}
    {hpar : IsValidParentList ct.parents}
    (hJT : (graphOfAdj adj).IsJunctionTree (treeOfParents ct.parents)
      (fun i : Fin ct.parents.length ↦
        {v : Fin adj.length | (ct.bags.getD i.1 []).getD v.1 false = true}))
    {wInt : List ℤ} (hwlen : wInt.length = adj.length)
    {st : List ℕ × List (List Bool)} {K Q : Fin ct.parents.length}
    (hinv : DPTableInv hpar hJT wInt (K.1 + 1) st)
    (hQ : Q ∈ subtreeNodes hJT ⟨0, hpar.pos⟩ K)
    {v : Fin adj.length}
    (hv : v ∈ (bagFinset (fun i : Fin ct.parents.length ↦
        {u : Fin adj.length | (ct.bags.getD i.1 []).getD u.1 false = true}) Q ∩
      bagFinset (fun i : Fin ct.parents.length ↦
        {u : Fin adj.length | (ct.bags.getD i.1 []).getD u.1 false = true}) K) \
      parentBag hJT ⟨0, hpar.pos⟩ K) :
    let bag := fun i : Fin ct.parents.length ↦
      {u : Fin adj.length | (ct.bags.getD i.1 []).getD u.1 false = true}
    let R : Fin ct.parents.length := ⟨0, hpar.pos⟩
    let wQ : Fin adj.length → ℚ := fun u ↦ (wInt.getD u.1 0 : ℚ)
    let cand := dpCandidate ct wInt st.1 st.2 K.1 Q.1 v.1
    let Sc : Finset (Fin adj.length) := Finset.univ.filter fun u ↦ cand.2.getD u.1 false = true
    Sc ⊆ subVerts hJT R K ∧ IsClusterSolution (graphOfAdj adj) Sc ∧
    (setWeight wQ Sc ≤ (cand.1 : ℚ)) ∧
    ((∀ X ⊆ (bagFinset bag Q \ parentBag hJT R K).erase v,
        dpObjective hJT wQ R K v X ≤ (cand.1 : ℚ)) ∧
      (0 < cand.1 → setWeight wQ Sc = (cand.1 : ℚ))) := by
  classical
  let bag : Fin ct.parents.length → Set (Fin adj.length) :=
    fun i ↦ {u | (ct.bags.getD i.1 []).getD u.1 false = true}
  let G := graphOfAdj adj
  let m := ct.parents.length
  let n := adj.length
  let R : Fin m := ⟨0, hpar.pos⟩
  let hT := treeOfParents_isTree hpar
  let wQ : Fin n → ℚ := fun u ↦ (wInt.getD u.1 0 : ℚ)
  rcases hinv with ⟨hval_len, hsol_len, hnode⟩
  -- Helper characterizing `parentBagBits ct M`.
  have hpBag_iff : ∀ (M : Fin m) (x : Fin n),
      (parentBagBits ct M.1).getD x.1 false = true ↔ x ∈ parentBag hJT R M := by
    intro M x
    unfold parentBagBits
    by_cases hM0 : M = R
    · subst hM0
      have h0 : ct.parents.getD R.1 none = none := hpar.root_none
      rw [h0, Option.elim_none, List.getD_nil, parentBag_root]
      simp
    · have hpos : 0 < M.1 := Nat.pos_of_ne_zero fun h ↦ hM0 (Fin.ext h)
      obtain ⟨p, _, hp_eq⟩ := hpar.parent_lt M.1 hpos M.2
      obtain ⟨hp_len, htp⟩ := treeOfParents_treeParent hpar hM0 hp_eq
      rw [hp_eq, Option.elim_some, parentBag_of_ne hJT hM0, htp, mem_bagFinset]
      rfl
  -- Helper characterizing `childrenSum` and `nodeSurplus` for strict descendants of `K`.
  have hchSum_eq : ∀ M : Fin m, K.1 < M.1 →
      (childrenSum ct.parents st.1 M.1 : ℚ) =
        ∑ Z ∈ childrenNodes hJT R M, subVal hJT wQ R Z := by
    intro M hKM
    unfold childrenSum
    rw [Nat.cast_list_sum, List.map_map, list_sum_map_range]
    simp only [Function.comp_apply, Nat.cast_ite, Nat.cast_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun Z hZ ↦ ?_
    · ext Z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_childrenNodes]
      exact isChildBool_iff hpar M Z
    · have hch : hT.IsChild R M Z := mem_childrenNodes.mp hZ
      have hMZ : M.1 < Z.1 := lt_of_isAncestor_ne hpar hch.isAncestor hch.ne
      have hKZ : K.1 + 1 ≤ Z.1 := by omega
      exact (hnode Z hKZ).1
  have hsurplus_eq : ∀ M : Fin m, K.1 < M.1 →
      (nodeSurplus ct.parents st.1 M.1 : ℚ) = childSurplus hJT wQ R M := by
    intro M hKM
    unfold nodeSurplus
    rw [childSurplus_eq]
    have hM_val : (st.1.getD M.1 0 : ℚ) = subVal hJT wQ R M := (hnode M (by omega)).1
    have hch_val : (childrenSum ct.parents st.1 M.1 : ℚ) =
        ∑ Z ∈ childrenNodes hJT R M, subVal hJT wQ R Z := hchSum_eq M hKM
    have hle_q : (childrenSum ct.parents st.1 M.1 : ℚ) ≤ (st.1.getD M.1 0 : ℚ) := by
      rw [hM_val, hch_val]
      have := childSurplus_nonneg hJT wQ R M
      rw [childSurplus_eq] at this; linarith
    have hle_nat : childrenSum ct.parents st.1 M.1 ≤ st.1.getD M.1 0 := Nat.cast_le.mp hle_q
    rw [Nat.cast_sub hle_nat, hM_val, hch_val]
  -- Unpack `uList`, `fList`, `capTable`, `cutBits`.
  let uList := closureUList ct wInt.length K.1 Q.1 v.1
  let fList := closureFList ct K.1 v.1
  let kU := uList.length
  let kF := fList.length
  have hu_lt : ∀ i : Fin kU, uList[i.1] < n := fun i ↦ by
    have hmem := List.mem_filter.mp (List.getElem_mem i.2)
    have := List.mem_range.mp hmem.1; omega
  have hu_nodup : uList.Nodup := (List.nodup_range).filter _
  have hu_inj : Function.Injective (fun i : Fin kU ↦ (⟨uList[i.1], hu_lt i⟩ : Fin n)) := by
    intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hu_nodup).mp (congrArg Fin.val hij))
  have hf_lt : ∀ j : Fin kF, fList[j.1] < m := fun j ↦ by
    have hmem := List.mem_filter.mp (List.getElem_mem j.2)
    exact List.mem_range.mp hmem.1
  have hf_nodup : fList.Nodup := (List.nodup_range).filter _
  have hf_inj : Function.Injective (fun j : Fin kF ↦ (⟨fList[j.1], hf_lt j⟩ : Fin m)) := by
    intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hf_nodup).mp (congrArg Fin.val hij))
  let uVert : Fin kU ↪ Fin n := ⟨fun i ↦ ⟨uList[i.1], hu_lt i⟩, hu_inj⟩
  let fNode : Fin kF ↪ Fin m := ⟨fun j ↦ ⟨fList[j.1], hf_lt j⟩, hf_inj⟩
  have hu_range_eq : (Finset.univ : Finset (Fin kU)).map uVert =
      (bagFinset bag Q \ parentBag hJT R K).erase v := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_sdiff,
      mem_bagFinset, uVert]
    constructor
    · rintro ⟨i, hi⟩
      have hmem := List.mem_filter.mp (List.getElem_mem i.2)
      have hx_eq : x.1 = uList[i.1] := congrArg Fin.val hi.symm
      rw [← hx_eq] at hmem
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hmem
      refine ⟨fun hxv ↦ hmem.2.2 (congrArg Fin.val hxv), hmem.2.1.1, fun hxP ↦ ?_⟩
      have hT := (hpBag_iff K x).mpr hxP
      rw [hmem.2.1.2] at hT; cases hT
    · rintro ⟨hxv, hxQ, hxP⟩
      have hx_in : x.1 ∈ uList := by
        simp only [uList, closureUList, List.mem_filter, List.mem_range]
        refine ⟨by omega, ?_⟩
        have hxPf : (parentBagBits ct K.1).getD x.1 false = false :=
          Bool.eq_false_iff.mpr fun h ↦ hxP ((hpBag_iff K x).mp h)
        have hxQ' : (ct.bags.getD Q.1 []).getD x.1 false = true := hxQ
        have hne' : x.1 ≠ v.1 := fun h ↦ hxv (Fin.ext h)
        simp only [hxQ', hxPf, Bool.not_false, Bool.and_true, Bool.true_and, Bool.not_eq_true',
          beq_eq_false_iff_ne]
        exact hne'
      obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem hx_in
      exact ⟨⟨i, hi_lt⟩, Fin.ext hi_eq⟩
  have hf_range_eq : (Finset.univ : Finset (Fin kF)).map fNode =
      (subtreeNodes hJT R K \ {K}).filter fun M ↦ v ∉ bagFinset bag M := by
    ext M
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_singleton, mem_subtreeNodes, mem_bagFinset, fNode]
    constructor
    · rintro ⟨j, hj⟩
      have hmem := List.mem_filter.mp (List.getElem_mem j.2)
      have hM_eq : M.1 = fList[j.1] := congrArg Fin.val hj.symm
      rw [← hM_eq] at hmem
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hmem
      refine ⟨⟨(isAnc_iff hpar K M).mp hmem.2.1.1, fun hMK ↦ hmem.2.1.2 (congrArg Fin.val hMK)⟩,
        fun hvM ↦ ?_⟩
      change (ct.bags.getD M.1 []).getD v.1 false = true at hvM
      rw [hmem.2.2] at hvM; cases hvM
    · rintro ⟨⟨hanc, hne⟩, hvnotM⟩
      have hM_in : M.1 ∈ fList := by
        simp only [fList, closureFList, List.mem_filter, List.mem_range]
        refine ⟨M.2, ?_⟩
        have hanc' := (isAnc_iff hpar K M).mpr hanc
        have hne' : M.1 ≠ K.1 := fun h ↦ hne (Fin.ext h)
        have hvF : (ct.bags.getD M.1 []).getD v.1 false = false :=
          Bool.eq_false_iff.mpr hvnotM
        simp only [hanc', hvF, Bool.not_false, Bool.and_true, Bool.true_and, Bool.not_eq_true',
          beq_eq_false_iff_ne]
        exact hne'
      obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hM_in
      exact ⟨⟨j, hj_lt⟩, Fin.ext hj_eq⟩
  -- Define the formal `closureNetwork` parameters matching `buildClosureCapTable`.
  let wU : Fin kU → ℤ := fun i ↦ wInt.getD uList[i.1] 0
  let pen : Fin kF → ℕ := fun j ↦ nodeSurplus ct.parents st.1 fList[j.1]
  let hit : Fin kU → Fin kF → Bool := fun i j ↦ (ct.bags.getD fList[j.1] []).getD uList[i.1] false
  let capTable := buildClosureCapTable ct wInt st.1 K.1 Q.1 v.1
  have hcap_len : capTable.length = 2 + kU + kF := by
    dsimp only [capTable, buildClosureCapTable, kU, kF, uList, fList]; simp
  have hcap_ge2 : 2 ≤ capTable.length := by omega
  have hbigCap_eq : 1 + (uList.map fun u ↦ (wInt.getD u 0).toNat).sum = closureBigCap wU := by
    rw [closureBigCap_eq]
    congr 1
    have hmap2 : uList.map (fun u ↦ (wInt.getD u 0).toNat) =
        (List.range kU).map (fun i ↦ (wInt.getD (uList.getD i 0) 0).toNat) := by
      apply List.ext_getElem
      · simp [kU]
      · intro i hi1 hi2
        have hi : i < uList.length := by simpa using hi1
        simp only [List.getElem_map, List.getElem_range]
        have hget : uList.getD i 0 = uList[i] := by simp [List.getD_eq_getElem?_getD, hi]
        rw [hget]
    rw [hmap2, list_sum_map_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.1 < uList.length := i.2
    have hget : uList.getD i.1 0 = uList[i.1] := by simp [List.getD_eq_getElem?_getD, hi]
    dsimp only [wU]
    rw [hget]
  have hN_cap : ∀ a b : Fin capTable.length,
      (networkOfCapTable capTable hcap_ge2).cap a b =
        (closureNetwork kU kF wU pen hit).cap (a.cast hcap_len) (b.cast hcap_len) := by
    intro a b
    have ha : a.1 < 2 + kU + kF := hcap_len ▸ a.2
    have hb : b.1 < 2 + kU + kF := hcap_len ▸ b.2
    rw [networkOfCapTable_cap_eq, closureNetwork_cap_eq]
    let entry (a' b' : ℕ) : ℕ :=
      if a' == 0 && decide (2 ≤ b') && decide (b' < 2 + kU) then
        (wInt.getD (uList.getD (b' - 2) 0) 0).toNat
      else if decide (2 ≤ a') && decide (a' < 2 + kU) && decide (2 + kU ≤ b') then
        if (ct.bags.getD (fList.getD (b' - (2 + kU)) 0) []).getD
            (uList.getD (a' - 2) 0) false then
          1 + (uList.map fun u ↦ (wInt.getD u 0).toNat).sum
        else 0
      else if decide (2 + kU ≤ a') && b' == 1 then
        nodeSurplus ct.parents st.1 (fList.getD (a' - (2 + kU)) 0)
      else 0
    have hlhs : (((List.range (2 + kU + kF)).map fun a' ↦
        (List.range (2 + kU + kF)).map fun b' ↦ entry a' b').getD a.1 []).getD b.1 0 =
        entry a.1 b.1 := by
      have hrow : ((List.range (2 + kU + kF)).map fun a' ↦
          (List.range (2 + kU + kF)).map fun b' ↦ entry a' b').getD a.1 [] =
          (List.range (2 + kU + kF)).map fun b' ↦ entry a.1 b' := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ha,
          Option.map_some, Option.getD_some]
      rw [hrow, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hb,
        Option.map_some, Option.getD_some]
    change (((List.range (2 + kU + kF)).map fun a' ↦
        (List.range (2 + kU + kF)).map fun b' ↦ entry a' b').getD a.1 []).getD b.1 0 = _
    rw [hlhs]
    dsimp only [entry, Fin.val_cast]
    by_cases h1 : a.1 = 0 ∧ 2 ≤ b.1 ∧ b.1 < 2 + kU
    · have hb' : b.1 - 2 < uList.length := by omega
      have h1b : (a.1 == 0 && decide (2 ≤ b.1) && decide (b.1 < 2 + kU)) = true := by
        simp [h1.1, h1.2.1, h1.2.2]
      rw [ite_eq_left h1b, dite_eq_left_of_eq_true (eq_true h1)]
      have hget : uList.getD (b.1 - 2) 0 = uList[b.1 - 2] := by
        simp [List.getD_eq_getElem?_getD, hb']
      dsimp only [wU]
      exact congrArg (fun x ↦ (wInt.getD x 0).toNat) hget
    · have h1b : (a.1 == 0 && decide (2 ≤ b.1) && decide (b.1 < 2 + kU)) = false := by
        rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq] at h; exact h1 ⟨h.1.1, h.1.2, h.2⟩
      rw [ite_eq_right (by rw [h1b]; exact Bool.false_ne_true),
        dite_eq_right_of_eq_false (eq_false h1)]
      by_cases h2 : 2 ≤ a.1 ∧ a.1 < 2 + kU ∧ 2 + kU ≤ b.1
      · have ha' : a.1 - 2 < uList.length := by omega
        have hb' : b.1 - (2 + kU) < fList.length := by omega
        have h2b : (decide (2 ≤ a.1) && decide (a.1 < 2 + kU) && decide (2 + kU ≤ b.1)) = true := by
          simp [h2.1, h2.2.1, h2.2.2]
        rw [ite_eq_left h2b, dite_eq_left_of_eq_true (eq_true h2)]
        have hgu : uList.getD (a.1 - 2) 0 = uList[a.1 - 2] := by
          simp [List.getD_eq_getElem?_getD, ha']
        have hgf : fList.getD (b.1 - (2 + kU)) 0 = fList[b.1 - (2 + kU)] := by
          simp [List.getD_eq_getElem?_getD, hb']
        dsimp only [hit]
        rw [hgu, hgf, hbigCap_eq]
      · have h2b : (decide (2 ≤ a.1) && decide (a.1 < 2 + kU) && decide (2 + kU ≤ b.1)) =
        false := by
          rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true,
            decide_eq_true_eq] at h; exact h2 ⟨h.1.1, h.1.2, h.2⟩
        rw [ite_eq_right (by rw [h2b]; exact Bool.false_ne_true),
          dite_eq_right_of_eq_false (eq_false h2)]
        by_cases h3 : 2 + kU ≤ a.1 ∧ b.1 = 1
        · have ha' : a.1 - (2 + kU) < fList.length := by omega
          have h3b : (decide (2 + kU ≤ a.1) && (b.1 == 1)) = true := by simp [h3.1, h3.2]
          rw [ite_eq_left h3b, dite_eq_left_of_eq_true (eq_true h3)]
          have hgf : fList.getD (a.1 - (2 + kU)) 0 = fList[a.1 - (2 + kU)] := by
            simp [List.getD_eq_getElem?_getD, ha']
          dsimp only [pen]
          exact congrArg (nodeSurplus ct.parents st.1) hgf
        · have h3b : (decide (2 + kU ≤ a.1) && (b.1 == 1)) = false := by
            rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, beq_iff_eq,
              decide_eq_true_eq] at h; exact h3 h
          rw [ite_eq_right (by rw [h3b]; exact Bool.false_ne_true),
            dite_eq_right_of_eq_false (eq_false h3)]
  let cutBits := edmondsKarpMinCut capTable
  obtain ⟨hcut_len, hcut_min⟩ := edmondsKarpMinCut_isMinCut capTable hcap_ge2
  let A : Finset (Fin (2 + kU + kF)) :=
    (Finset.univ.filter fun a : Fin capTable.length ↦ cutBits.getD a.1 false = true).map
      ⟨Fin.cast hcap_len, Fin.cast_injective hcap_len⟩
  have hA_min : (closureNetwork kU kF wU pen hit).IsMinCut A :=
    isMinCut_cast hcap_len
      ((networkOfCapTable_s_val _ _).trans (closureNetwork_s_val _ _ _ _ _).symm)
      ((networkOfCapTable_t_val _ _).trans (closureNetwork_t_val _ _ _ _ _).symm)
      hN_cap hcut_min
  have hA_mem : ∀ x : Fin (2 + kU + kF), x ∈ A ↔ cutBits.getD x.1 false = true := by
    intro x
    simp only [A, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hx; exact ⟨⟨x.1, hcap_len.symm ▸ x.2⟩, hx, Fin.ext rfl⟩
  let Xidx : Finset (Fin kU) := closureSelectionOfCut wU A
  have hXidx_opt := (closure_max_eq_of_isMinCut kU kF wU pen hit hA_min).1
  -- Show `cBits` represents `C* := insert v (Xidx.map uVert)`.
  let Xstar : Finset (Fin n) := Xidx.map uVert
  let Cstar : Finset (Fin n) := insert v Xstar
  have hXstar_sub : Xstar ⊆ (bagFinset bag Q \ parentBag hJT R K).erase v := by
    rw [← hu_range_eq]
    exact Finset.map_subset_map.mpr (Finset.subset_univ _)
  have hcBits_iff : ∀ x : Fin n,
      (((List.range wInt.length).map fun y ↦
        (y == v.1) || (List.range kU).any fun i ↦
          (uList.getD i 0 == y) && decide (0 < wInt.getD y 0) &&
            cutBits.getD (2 + i) false).getD x.1 false = true) ↔ x ∈ Cstar := by
    intro x
    have hx_lt : x.1 < wInt.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hx_lt,
      Option.map_some, Option.getD_some, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    simp only [Cstar, Xstar, Xidx, Finset.mem_insert, Finset.mem_map,
      mem_closureSelectionOfCut, List.mem_range, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, hA_mem, closureItemVert_val]
    constructor
    · rintro (hxv | ⟨i, hi, ⟨hux, hpos⟩, hcut⟩)
      · exact .inl (Fin.ext hxv)
      · right
        have hi' : i < uList.length := hi
        have hget : uList.getD i 0 = uList[i] := by simp [List.getD_eq_getElem?_getD, hi']
        rw [hget] at hux
        refine ⟨⟨i, hi⟩, ⟨?_, hcut⟩, Fin.ext hux⟩
        dsimp only [wU]
        rw [hux]
        exact hpos
    · rintro (rfl | ⟨i, ⟨hpos, hcut⟩, rfl⟩)
      · exact .inl rfl
      · right
        refine ⟨i.1, i.2, ⟨?_, ?_⟩, hcut⟩
        · have hi' : i.1 < uList.length := i.2
          have hget : uList.getD i.1 0 = uList[i.1] := by simp [List.getD_eq_getElem?_getD, hi']
          dsimp only [uVert]
          rw [hget]
          rfl
        · exact hpos
  -- Clique & intersection properties of `Cstar`.
  have hCstar_cl : G.IsClique (Cstar : Set (Fin n)) := by
    intro a ha b hb hne
    have haQ : a ∈ bagFinset bag Q := by
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | h
      · exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1
      · exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (hXstar_sub h))).1
    have hbQ : b ∈ bagFinset bag Q := by
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | h
      · exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1
      · exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (hXstar_sub h))).1
    exact bagFinset_isClique hJT Q haQ hbQ hne
  have hCstar_K : (Cstar ∩ bagFinset bag K).Nonempty :=
    ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_insert_self v Xstar,
      (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).2⟩⟩
  have hCstar_sub : Cstar ⊆ subVerts hJT R K := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | huX
    · exact mem_subVerts.mpr
        ⟨⟨Q, hQ, (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1⟩, (Finset.mem_sdiff.mp hv).2⟩
    · have huQ := Finset.mem_of_mem_erase (hXstar_sub huX)
      exact mem_subVerts.mpr
        ⟨⟨Q, hQ, (Finset.mem_sdiff.mp huQ).1⟩, (Finset.mem_sdiff.mp huQ).2⟩
  -- Characterize `survList` vs `survivingRoots hJT R K Cstar`.
  let cBits : List Bool := (List.range wInt.length).map fun y ↦
    (y == v.1) || (List.range kU).any fun i ↦
      (uList.getD i 0 == y) && decide (0 < wInt.getD y 0) && cutBits.getD (2 + i) false
  have hsurv_iff : ∀ Z : Fin m,
      (isAnc ct.parents K.1 Z.1 && !(Z.1 == K.1) &&
        !((List.range wInt.length).any fun x ↦ (ct.bags.getD Z.1 []).getD x false &&
          cBits.getD x false) &&
        ((List.range wInt.length).any fun x ↦ (parentBagBits ct Z.1).getD x false &&
          cBits.getD x false)) = true ↔ Z ∈ survivingRoots hJT R K Cstar := by
    intro Z
    simp only [mem_survivingRoots, Finset.mem_sdiff, Finset.mem_singleton,
      mem_subtreeNodes, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      beq_iff_eq, List.any_eq_true, List.mem_range, not_exists, not_and]
    have hdisj_iff : (∀ x < wInt.length, (ct.bags.getD Z.1 []).getD x false = true →
        ¬ cBits.getD x false = true) ↔ Disjoint (bagFinset bag Z) Cstar := by
      rw [Finset.disjoint_left]
      constructor
      · intro h u huZ huC
        exact h u.1 (by omega) (mem_bagFinset.mp huZ) ((hcBits_iff u).mpr huC)
      · intro h x hx hxZ hxC
        have hx' : x < n := by omega
        exact h (mem_bagFinset.mpr hxZ) ((hcBits_iff ⟨x, hx'⟩).mp hxC)
    have hhit_iff : (∃ x < wInt.length, (parentBagBits ct Z.1).getD x false = true ∧
        cBits.getD x false = true) ↔ (parentBag hJT R Z ∩ Cstar).Nonempty := by
      constructor
      · rintro ⟨x, hx, hxP, hxC⟩
        have hx' : x < n := by omega
        exact ⟨⟨x, hx'⟩, Finset.mem_inter.mpr
          ⟨(hpBag_iff Z ⟨x, hx'⟩).mp hxP, (hcBits_iff ⟨x, hx'⟩).mp hxC⟩⟩
      · rintro ⟨u, hu⟩
        obtain ⟨huP, huC⟩ := Finset.mem_inter.mp hu
        exact ⟨u.1, by omega, (hpBag_iff Z u).mpr huP, (hcBits_iff u).mpr huC⟩
    rw [isAnc_iff hpar K Z, hdisj_iff, hhit_iff]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨⟨h1, fun h ↦ h2 (congrArg Fin.val h)⟩, h3, h4⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨⟨h1, fun h ↦ h2 (Fin.ext h)⟩, h3⟩, h4⟩
  -- Compare `dpObjective` with `closureObjective` for every `Y ⊆ U`.
  have hobj_eq : ∀ Y : Finset (Fin kU),
      dpObjective hJT wQ R K v (Y.map uVert) =
        wQ v + (∑ Z ∈ childrenNodes hJT R K, subVal hJT wQ R Z) -
          (∑ M ∈ (subtreeNodes hJT R K \ {K}).filter fun M ↦ v ∈ bagFinset bag M,
            childSurplus hJT wQ R M) +
          (closureObjective wU pen hit Y : ℚ) := by
    intro Y
    have hY_sub : Y.map uVert ⊆ (bagFinset bag Q \ parentBag hJT R K).erase v := by
      rw [← hu_range_eq]; exact Finset.map_subset_map.mpr (Finset.subset_univ Y)
    rw [dpObjective_eq_telescoped hJT wQ R K Q hv hY_sub]
    congr 1
    rw [closureObjective_eq, Int.cast_sub, Int.cast_sum, Int.cast_sum]
    congr 1
    · simp [setWeight_eq, Finset.sum_map, wQ, wU, uVert]
    · rw [← hf_range_eq, Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hM_mem : fNode j ∈ subtreeNodes hJT R K \ {K} :=
        (Finset.mem_filter.mp (hf_range_eq ▸ Finset.mem_map_of_mem fNode (Finset.mem_univ j))).1
      have hKM : K.1 < (fNode j).1 := lt_of_isAncestor_ne hpar
        (mem_subtreeNodes.mp (Finset.mem_sdiff.mp hM_mem).1)
        (Ne.symm (by simpa using (Finset.mem_sdiff.mp hM_mem).2))
      have hpen_j : (pen j : ℚ) = childSurplus hJT wQ R (fNode j) := hsurplus_eq (fNode j) hKM
      have hhit_iff : (bagFinset bag (fNode j) ∩ Y.map uVert).Nonempty ↔
          ∃ i ∈ Y, hit i j = true := by
        constructor
        · rintro ⟨x, hx⟩
          obtain ⟨hxM, hxY⟩ := Finset.mem_inter.mp hx
          obtain ⟨i, hiY, rfl⟩ := Finset.mem_map.mp hxY
          exact ⟨i, hiY, mem_bagFinset.mp hxM⟩
        · rintro ⟨i, hiY, hhi⟩
          exact ⟨uVert i, Finset.mem_inter.mpr
            ⟨mem_bagFinset.mpr hhi, Finset.mem_map_of_mem uVert hiY⟩⟩
      by_cases hne : ∃ i ∈ Y, hit i j = true
      · have hne' : (bagFinset bag (fNode j) ∩ Y.map uVert).Nonempty := hhit_iff.mpr hne
        dsimp only [bag] at hne'
        simp only [hne, hne', ↓reduceIte, Int.cast_natCast, hpen_j]
      · have hne' : ¬ (bagFinset bag (fNode j) ∩ Y.map uVert).Nonempty := mt hhit_iff.mp hne
        dsimp only [bag] at hne'
        simp only [hne, hne', ↓reduceIte, Int.cast_zero]
  -- Evaluate the candidate solution `Sc` and its weight.
  let cand := dpCandidate ct wInt st.1 st.2 K.1 Q.1 v.1
  let Sc : Finset (Fin n) := Finset.univ.filter fun u ↦ cand.2.getD u.1 false = true
  let solOf (Z : Fin m) : Finset (Fin n) :=
    Finset.univ.filter fun u ↦ (st.2.getD Z.1 []).getD u.1 false = true
  have hSc_eq : Sc = Cstar ∪ (survivingRoots hJT R K Cstar).biUnion solOf := by
    ext x
    have hx_lt : x.1 < wInt.length := by omega
    simp only [Sc, cand, dpCandidate, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_biUnion, solOf]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hx_lt,
      Option.map_some, Option.getD_some, Bool.or_eq_true, List.any_eq_true]
    rw [hcBits_iff x]
    refine or_congr Iff.rfl ?_
    constructor
    · rintro ⟨Z, hZ_mem, hxZ⟩
      obtain ⟨hZ_r, hZ_cond⟩ := List.mem_filter.mp hZ_mem
      have hZ_lt : Z < m := List.mem_range.mp hZ_r
      exact ⟨⟨Z, hZ_lt⟩, (hsurv_iff ⟨Z, hZ_lt⟩).mp hZ_cond, hxZ⟩
    · rintro ⟨Z, hZ_surv, hxZ⟩
      exact ⟨Z.1, List.mem_filter.mpr ⟨List.mem_range.mpr Z.2, (hsurv_iff Z).mpr hZ_surv⟩, hxZ⟩
  have hsurv_gt : ∀ Z ∈ survivingRoots hJT R K Cstar, K.1 < Z.1 := by
    intro Z hZ
    have hZm := (mem_survivingRoots.mp hZ).1
    exact lt_of_isAncestor_ne hpar (mem_subtreeNodes.mp (Finset.mem_sdiff.mp hZm).1)
      (Ne.symm (by simpa using (Finset.mem_sdiff.mp hZm).2))
  obtain ⟨hpd_sub, hno_sub⟩ := survivingRoots_disjoint_and_no_edges hJT R K hCstar_cl hCstar_K
  have hU_sub : (survivingRoots hJT R K Cstar).biUnion solOf ⊆
      subVerts hJT R K \ closedNeighborFinset G Cstar := by
    rw [subVerts_sdiff_closedNeighbors_eq_biUnion hJT R K hCstar_cl hCstar_K]
    intro u hu
    obtain ⟨Z, hZ, huZ⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_biUnion.mpr ⟨Z, hZ, (hnode Z (by have := hsurv_gt Z hZ; omega)).2.1 huZ⟩
  have hSc_sub : Sc ⊆ subVerts hJT R K := by
    rw [hSc_eq]
    exact Finset.union_subset hCstar_sub (hU_sub.trans Finset.sdiff_subset)
  have hU_sol : IsClusterSolution G ((survivingRoots hJT R K Cstar).biUnion solOf) := by
    refine isClusterSolution_biUnion_of_no_edges (fun Z hZ ↦ (hnode Z (by
      have := hsurv_gt Z hZ; omega)).2.2.1) fun Z₁ h1 Z₂ h2 hne u hu v' hv' ↦ ?_
    exact hno_sub Z₁ h1 Z₂ h2 hne u ((hnode Z₁ (by have := hsurv_gt Z₁ h1; omega)).2.1 hu)
      v' ((hnode Z₂ (by have := hsurv_gt Z₂ h2; omega)).2.1 hv')
  have hSc_sol : IsClusterSolution G Sc := by
    rw [hSc_eq]
    refine (IsClusterSolution.of_isClique hCstar_cl).union_of_no_edges hU_sol
      fun a ha b hb hadj ↦ ?_
    exact (Finset.mem_sdiff.mp (hU_sub hb)).2 (mem_closedNeighborFinset.mpr (.inr ⟨a, ha, hadj⟩))
  have hdisj_CU : Disjoint Cstar ((survivingRoots hJT R K Cstar).biUnion solOf) :=
    Finset.disjoint_left.mpr fun u hu huU ↦
      (Finset.mem_sdiff.mp (hU_sub huU)).2 (subset_closedNeighborFinset G Cstar hu)
  have hpd_sol : (survivingRoots hJT R K Cstar : Set (Fin m)).PairwiseDisjoint solOf := by
    intro Z₁ h1 Z₂ h2 hne
    exact (hpd_sub h1 h2 hne).mono
      (hnode Z₁ (by have := hsurv_gt Z₁ h1; omega)).2.1
      (hnode Z₂ (by have := hsurv_gt Z₂ h2; omega)).2.1
  have hSc_wt_eq_dpObj : setWeight wQ Sc = dpObjective hJT wQ R K v Xstar := by
    rw [hSc_eq, setWeight_union_of_disjoint wQ hdisj_CU, setWeight_biUnion wQ _ _ hpd_sol,
      dpObjective_eq,
        maxClusterWeightOn_subVerts_sdiff_closedNeighbors hJT wQ R K hCstar_cl hCstar_K]
    congr 1
    refine Finset.sum_congr rfl fun Z hZ ↦ ?_
    have hZ_spec := hnode Z (by have := hsurv_gt Z hZ; omega)
    rw [hZ_spec.2.2.2, hZ_spec.1]
  -- Relate `cWeight + survWeight` to `setWeight wQ Sc`.
  let cWeight : ℤ :=
    ((List.range wInt.length).map fun x ↦ if cBits.getD x false then wInt.getD x 0 else 0).sum
  let survWeight : ℕ :=
    (((List.range m).filter fun Z ↦
      isAnc ct.parents K.1 Z && !(Z == K.1) &&
        !((List.range wInt.length).any fun x ↦ (ct.bags.getD Z []).getD x false &&
          cBits.getD x false) &&
        ((List.range wInt.length).any fun x ↦ (parentBagBits ct Z).getD x false &&
          cBits.getD x false)).map fun Z ↦ st.1.getD Z 0).sum
  have hcWeight_eq : (cWeight : ℚ) = setWeight wQ Cstar := by
    simp only [cWeight, Int.cast_list_sum, List.map_map]
    rw [list_sum_map_range, setWeight_eq]
    have hconv : (∑ i : Fin wInt.length,
        ((if cBits.getD i.1 false = true then wInt.getD i.1 0 else 0 : ℤ) : ℚ)) =
        ∑ i : Fin n, if i ∈ Cstar then wQ i else 0 := by
      refine Finset.sum_bij (fun i _ ↦ (⟨i.1, by omega⟩ : Fin n)) (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Fin.ext (congrArg (fun t : Fin n ↦ t.1) h))
        (fun b _ ↦ ⟨⟨b.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun i _ ↦ ?_
      have hiff := hcBits_iff ⟨i.1, by omega⟩
      by_cases hc : cBits.getD i.1 false = true
      · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
      · rw [ite_eq_right hc, ite_eq_right (mt hiff.mpr hc)]; exact Int.cast_zero
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] at hconv
    simpa [Function.comp_apply] using hconv
  have hsurvWeight_eq : (survWeight : ℚ) =
    ∑ Z ∈ survivingRoots hJT R K Cstar, subVal hJT wQ R Z := by
    simp only [survWeight, Nat.cast_list_sum, List.map_map]
    rw [list_sum_filter_range]
    refine Finset.sum_congr ?_ fun Z hZ ↦ ?_
    · ext Z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hsurv_iff Z
    · exact (hnode Z (by have := hsurv_gt Z hZ; omega)).1
  have hsum_eq : ((cWeight + (survWeight : ℤ) : ℤ) : ℚ) = setWeight wQ Sc := by
    rw [Int.cast_add, Int.cast_natCast, hcWeight_eq, hsurvWeight_eq, hSc_wt_eq_dpObj,
      dpObjective_eq,
        maxClusterWeightOn_subVerts_sdiff_closedNeighbors hJT wQ R K hCstar_cl hCstar_K]
  have hsum_le_bound : cWeight + (survWeight : ℤ) ≤ (weightBound wInt : ℤ) := by
    have hq : ((cWeight + (survWeight : ℤ) : ℤ) : ℚ) ≤ ((weightBound wInt : ℤ) : ℚ) := by
      rw [hsum_eq]
      let e : Fin n ↪ Fin wInt.length :=
        ⟨fun x ↦ ⟨x.1, by omega⟩, fun a b h ↦ Fin.ext (congrArg (fun t : Fin wInt.length ↦ t.1) h)⟩
      have hSc_int : setWeight wQ Sc = ((∑ u ∈ Sc.map e, wInt.getD u.1 0 : ℤ) : ℚ) := by
        rw [setWeight_eq, Int.cast_sum, Finset.sum_map]; rfl
      rw [hSc_int]
      exact Int.cast_le.mpr (finset_sum_int_le_weightBound wInt _)
    exact Int.cast_le.mp hq
  have hcandVal_eq : cand.1 = (cWeight + (survWeight : ℤ)).toNat := by
    change natMin (weightBound wInt) (cWeight + (survWeight : ℤ)).toNat = _
    rw [natMin_eq_min]
    exact Nat.min_eq_right (by omega)
  refine ⟨hSc_sub, hSc_sol, ?_, ?_, ?_⟩
  · rw [hcandVal_eq, ← hsum_eq]
    exact_mod_cast Int.self_le_toNat (cWeight + (survWeight : ℤ))
  · intro X hX
    have hX_pre : ∃ Y : Finset (Fin kU), Y.map uVert = X := by
      refine ⟨Finset.univ.filter fun i ↦ uVert i ∈ X, ?_⟩
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hxX
        have hx_in : x ∈ (Finset.univ : Finset (Fin kU)).map uVert := hu_range_eq.symm ▸ hX hxX
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx_in
        exact ⟨i, hxX, rfl⟩
    obtain ⟨Y, rfl⟩ := hX_pre
    have hle_Xstar : dpObjective hJT wQ R K v (Y.map uVert) ≤ dpObjective hJT wQ R K v Xstar := by
      rw [hobj_eq Y, hobj_eq Xidx]
      have hopt : (closureObjective wU pen hit Y : ℚ) ≤ (closureObjective wU pen hit Xidx : ℚ) :=
        Int.cast_le.mpr (hXidx_opt Y)
      linarith
    have hle_cand : setWeight wQ Sc ≤ (cand.1 : ℚ) := by
      rw [hcandVal_eq, ← hsum_eq]
      exact_mod_cast Int.self_le_toNat (cWeight + (survWeight : ℤ))
    linarith [hSc_wt_eq_dpObj]
  · intro hpos_c
    rw [hcandVal_eq] at hpos_c ⊢
    rw [← hsum_eq]
    have hnonneg_z : 0 ≤ cWeight + (survWeight : ℤ) := by omega
    exact_mod_cast (Int.toNat_of_nonneg hnonneg_z).symm

/-- **Bottom-up clique-tree DP correctness**: on any valid nonempty chordal graph adjacency matrix,
rooted junction tree `ct`, and integer weight list `wInt`, `runCliqueTreeDP ct wInt` produces at
root `0` a feasible cluster subgraph of maximum weight under `wInt`. -/
theorem runCliqueTreeDP_spec {adj : List (List Bool)} {ct : CliqueTreeData}
    {hpar : IsValidParentList ct.parents}
    (hJT : (graphOfAdj adj).IsJunctionTree (treeOfParents ct.parents)
      (fun i : Fin ct.parents.length ↦
        {v : Fin adj.length | (ct.bags.getD i.1 []).getD v.1 false = true}))
    {wInt : List ℤ} (hwlen : wInt.length = adj.length) :
    let res := runCliqueTreeDP ct wInt
    let S₀ : Finset (Fin adj.length) :=
      Finset.univ.filter fun u ↦ (res.2.getD 0 []).getD u.1 false = true
    IsClusterSolution (graphOfAdj adj) S₀ ∧
      setWeight (fun u ↦ (wInt.getD u.1 0 : ℚ)) S₀ =
        maxClusterWeight (graphOfAdj adj) (fun u ↦ (wInt.getD u.1 0 : ℚ)) ∧
      (res.1.getD 0 0 : ℚ) =
        maxClusterWeight (graphOfAdj adj) (fun u ↦ (wInt.getD u.1 0 : ℚ)) := by
  classical
  let bag : Fin ct.parents.length → Set (Fin adj.length) :=
    fun i ↦ {u | (ct.bags.getD i.1 []).getD u.1 false = true}
  let G := graphOfAdj adj
  let m := ct.parents.length
  let n := adj.length
  let R : Fin m := ⟨0, hpar.pos⟩
  let hT := treeOfParents_isTree hpar
  let wQ : Fin n → ℚ := fun u ↦ (wInt.getD u.1 0 : ℚ)
  -- Step invariant for `dpNodeStep` at node `K`.
  have hstep : ∀ (K : Fin m) (st : List ℕ × List (List Bool)),
      DPTableInv hpar hJT wInt (K.1 + 1) st →
      DPTableInv hpar hJT wInt K.1 (dpNodeStep ct wInt st K.1) := by
    intro K st hinv
    rcases hinv with ⟨hval_len, hsol_len, hnode⟩
    let chList := (List.range m).filter fun Z ↦ isChildBool ct.parents K.1 Z
    let val0 := natMin (weightBound wInt) ((chList.map fun Z ↦ st.1.getD Z 0).sum)
    let sol0 := (List.range wInt.length).map fun x ↦
      chList.any fun Z ↦ (st.2.getD Z []).getD x false
    -- Analyze Branch 1 (`val0`, `sol0`).
    let solOf (Z : Fin m) : Finset (Fin n) :=
      Finset.univ.filter fun u ↦ (st.2.getD Z.1 []).getD u.1 false = true
    let S0 : Finset (Fin n) := Finset.univ.filter fun u ↦ sol0.getD u.1 false = true
    have hS0_eq : S0 = (childrenNodes hJT R K).biUnion solOf := by
      ext x
      have hx_lt : x.1 < wInt.length := by omega
      simp only [S0, sol0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, solOf]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hx_lt,
        Option.map_some, Option.getD_some, List.any_eq_true]
      constructor
      · rintro ⟨Z, hZ_mem, hxZ⟩
        obtain ⟨hZ_r, hZ_ch⟩ := List.mem_filter.mp hZ_mem
        have hZ_lt : Z < m := List.mem_range.mp hZ_r
        exact ⟨⟨Z, hZ_lt⟩,
          mem_childrenNodes.mpr ((isChildBool_iff hpar K ⟨Z, hZ_lt⟩).mp hZ_ch), hxZ⟩
      · rintro ⟨Z, hZ_ch, hxZ⟩
        exact ⟨Z.1, List.mem_filter.mpr ⟨List.mem_range.mpr Z.2,
          (isChildBool_iff hpar K Z).mpr (mem_childrenNodes.mp hZ_ch)⟩, hxZ⟩
    have hch_gt : ∀ Z ∈ childrenNodes hJT R K, K.1 < Z.1 := fun Z hZ ↦ by
      have hch := mem_childrenNodes.mp hZ
      exact lt_of_isAncestor_ne hpar hch.isAncestor hch.ne
    have hch_incomp : ∀ Z₁ ∈ childrenNodes hJT R K, ∀ Z₂ ∈ childrenNodes hJT R K, Z₁ ≠ Z₂ →
        ¬ hT.IsAncestor R Z₁ Z₂ := by
      intro Z₁ h1 Z₂ h2 hne h12
      have hch₁ := mem_childrenNodes.mp h1
      have hch₂ := mem_childrenNodes.mp h2
      have hZ₂R : Z₂ ≠ R := hch₂.ne_root
      rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hZ₂R).mp h12 with rfl | h
      · exact hne rfl
      · rw [hT.isAncestor_treeParent_of_isChild hch₂] at h
        have := hT.isAncestor_antisymm hch₁.isAncestor h
        exact hch₁.ne this
    have hS0_sub : S0 ⊆ subVerts hJT R K := by
      rw [hS0_eq]
      intro u hu
      obtain ⟨Z, hZ, huZ⟩ := Finset.mem_biUnion.mp hu
      exact subVerts_subset_of_isAncestor hJT (mem_childrenNodes.mp hZ).isAncestor
        ((hnode Z (by have := hch_gt Z hZ; omega)).2.1 huZ)
    have hS0_sol : IsClusterSolution G S0 := by
      rw [hS0_eq]
      refine isClusterSolution_biUnion_of_no_edges
        (fun Z hZ ↦ (hnode Z (by have := hch_gt Z hZ; omega)).2.2.1) fun Z₁ h1 Z₂ h2 hne u hu v hv ↦
        (disjoint_and_no_edge_subVerts_of_incomparable hJT (hch_incomp Z₁ h1 Z₂ h2 hne)
          (hch_incomp Z₂ h2 Z₁ h1 (Ne.symm hne))).2
          u ((hnode Z₁ (by have := hch_gt Z₁ h1; omega)).2.1 hu)
          v ((hnode Z₂ (by have := hch_gt Z₂ h2; omega)).2.1 hv)
    have hpd_ch : (childrenNodes hJT R K : Set (Fin m)).PairwiseDisjoint solOf := by
      intro Z₁ h1 Z₂ h2 hne
      exact ((disjoint_and_no_edge_subVerts_of_incomparable hJT (hch_incomp Z₁ h1 Z₂ h2 hne)
        (hch_incomp Z₂ h2 Z₁ h1 (Ne.symm hne))).1).mono
        (hnode Z₁ (by have := hch_gt Z₁ h1; omega)).2.1
        (hnode Z₂ (by have := hch_gt Z₂ h2; omega)).2.1
    have hS0_wt : setWeight wQ S0 = ∑ Z ∈ childrenNodes hJT R K, subVal hJT wQ R Z := by
      rw [hS0_eq, setWeight_biUnion wQ _ _ hpd_ch]
      refine Finset.sum_congr rfl fun Z hZ ↦ ?_
      have hZ_spec := hnode Z (by have := hch_gt Z hZ; omega)
      rw [hZ_spec.2.2.2, hZ_spec.1]
    have hval0_eq : (val0 : ℚ) = ∑ Z ∈ childrenNodes hJT R K, subVal hJT wQ R Z := by
      have hsum_q : (((chList.map fun Z ↦ st.1.getD Z 0).sum : ℕ) : ℚ) =
          ∑ Z ∈ childrenNodes hJT R K, subVal hJT wQ R Z := by
        rw [Nat.cast_list_sum, List.map_map]
        dsimp only [chList]
        rw [list_sum_filter_range]
        refine Finset.sum_congr ?_ fun Z hZ ↦ ?_
        · ext Z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_childrenNodes]
          exact isChildBool_iff hpar K Z
        · exact (hnode Z (by have := hch_gt Z hZ; omega)).1
      have hle_b : (chList.map fun Z ↦ st.1.getD Z 0).sum ≤ weightBound wInt := by
        have hq : (((chList.map fun Z ↦ st.1.getD Z 0).sum : ℕ) : ℚ) ≤ (weightBound wInt : ℚ) := by
          rw [hsum_q, ← hS0_wt]
          let e : Fin n ↪ Fin wInt.length :=
            ⟨fun x ↦ ⟨x.1, by omega⟩,
              fun a b h ↦ Fin.ext (congrArg (fun t : Fin wInt.length ↦ t.1) h)⟩
          have hS0_int : setWeight wQ S0 = ((∑ u ∈ S0.map e, wInt.getD u.1 0 : ℤ) : ℚ) := by
            rw [setWeight_eq, Int.cast_sum, Finset.sum_map]; rfl
          rw [hS0_int]
          exact_mod_cast finset_sum_int_le_weightBound wInt _
        exact Nat.cast_le.mp hq
      have hv_eq : val0 = (chList.map fun Z ↦ st.1.getD Z 0).sum := by
        dsimp only [val0]; rw [natMin_eq_min]; exact Nat.min_eq_right hle_b
      rw [hv_eq, hsum_q]
    -- Track optimality invariant through the `foldl` over `Q` and `v`.
    let CandOk (acc : ℕ × List Bool) : Prop :=
      let S : Finset (Fin n) := Finset.univ.filter fun u ↦ acc.2.getD u.1 false = true
      S ⊆ subVerts hJT R K ∧ IsClusterSolution G S ∧ setWeight wQ S = (acc.1 : ℚ)
    have hinit_ok : CandOk (val0, sol0) := ⟨hS0_sub, hS0_sol, by rw [hS0_wt, hval0_eq]⟩
    -- Helper for `dpBestForQ`.
    have hbestQ : ∀ (Q : Fin m), Q ∈ subtreeNodes hJT R K →
        ∀ (acc : ℕ × List Bool), CandOk acc →
          let res := dpBestForQ ct wInt st.1 st.2 K.1 Q.1 acc
          CandOk res ∧ acc.1 ≤ res.1 ∧
          ∀ v ∈ (bagFinset bag Q ∩ bagFinset bag K) \ parentBag hJT R K,
            ∀ X ⊆ (bagFinset bag Q \ parentBag hJT R K).erase v,
              dpObjective hJT wQ R K v X ≤ (res.1 : ℚ) := by
      intro Q hQ acc hacc
      have hpBag_K : ∀ x : Fin n,
          (parentBagBits ct K.1).getD x.1 false = true ↔ x ∈ parentBag hJT R K := by
        intro x; unfold parentBagBits
        by_cases hK0 : K = R
        · subst hK0; rw [hpar.root_none, Option.elim_none, List.getD_nil, parentBag_root]; simp
        · have hpos : 0 < K.1 := Nat.pos_of_ne_zero fun h ↦ hK0 (Fin.ext h)
          obtain ⟨p, _, hp_eq⟩ := hpar.parent_lt K.1 hpos K.2
          obtain ⟨hp_len, htp⟩ := treeOfParents_treeParent hpar hK0 hp_eq
          rw [hp_eq, Option.elim_some, parentBag_of_ne hJT hK0, htp, mem_bagFinset]; rfl
      -- Induction over prefixes `List.range k` of `List.range wInt.length`.
      have hloop : ∀ k ≤ wInt.length,
          let r := (List.range k).foldl (fun a v ↦
            if (ct.bags.getD Q.1 []).getD v false && (ct.bags.getD K.1 []).getD v false &&
                !(parentBagBits ct K.1).getD v false then
              let c := dpCandidate ct wInt st.1 st.2 K.1 Q.1 v
              if a.1 < c.1 then c else a
            else a) acc
          CandOk r ∧ acc.1 ≤ r.1 ∧
          ∀ (v : Fin n), v.1 < k →
            v ∈ (bagFinset bag Q ∩ bagFinset bag K) \ parentBag hJT R K →
            ∀ X ⊆ (bagFinset bag Q \ parentBag hJT R K).erase v,
              dpObjective hJT wQ R K v X ≤ (r.1 : ℚ) := by
        intro k hk
        induction k with
        | zero => exact ⟨hacc, le_rfl, fun v hv ↦ by omega⟩
        | succ k ih =>
          obtain ⟨hr_ok, hr_ge, hr_dom⟩ := ih (by omega)
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          set cur := (List.range k).foldl (fun a v ↦
            if (ct.bags.getD Q.1 []).getD v false && (ct.bags.getD K.1 []).getD v false &&
                !(parentBagBits ct K.1).getD v false then
              let c := dpCandidate ct wInt st.1 st.2 K.1 Q.1 v
              if a.1 < c.1 then c else a
            else a) acc
          have hk_n : k < n := by omega
          let vk : Fin n := ⟨k, hk_n⟩
          have hcond_iff : ((ct.bags.getD Q.1 []).getD k false &&
              (ct.bags.getD K.1 []).getD k false &&
              !(parentBagBits ct K.1).getD k false) = true ↔
              vk ∈ (bagFinset bag Q ∩ bagFinset bag K) \ parentBag hJT R K := by
            simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, Finset.mem_sdiff,
              Finset.mem_inter, mem_bagFinset]
            rw [← hpBag_K vk]
            rfl
          by_cases hcond : ((ct.bags.getD Q.1 []).getD k false &&
              (ct.bags.getD K.1 []).getD k false &&
              !(parentBagBits ct K.1).getD k false) = true
          · rw [ite_eq_left hcond]
            have hvk_in := hcond_iff.mp hcond
            obtain ⟨hSc_sub, hSc_sol, hSc_le, hSc_dom, hSc_eq_pos⟩ :=
              dpCandidate_spec (hpar := hpar) hJT hwlen ⟨hval_len, hsol_len, hnode⟩ hQ hvk_in
            set c := dpCandidate ct wInt st.1 st.2 K.1 Q.1 k
            by_cases hlt : cur.1 < c.1
            · rw [ite_eq_left hlt]
              have hc_pos : 0 < c.1 := by omega
              refine ⟨⟨hSc_sub, hSc_sol, hSc_eq_pos hc_pos⟩, by omega, fun v hv_lt hv_in X hX ↦ ?_⟩
              by_cases hvk : v.1 = k
              · have hveq : v = vk := Fin.ext hvk; subst hveq; exact hSc_dom X hX
              · exact (hr_dom v (by omega) hv_in X hX).trans (Nat.cast_le.mpr (le_of_lt hlt))
            · rw [ite_eq_right hlt]
              refine ⟨hr_ok, hr_ge, fun v hv_lt hv_in X hX ↦ ?_⟩
              by_cases hvk : v.1 = k
              · have hveq : v = vk := Fin.ext hvk; subst hveq
                exact (hSc_dom X hX).trans (Nat.cast_le.mpr (Nat.le_of_not_lt hlt))
              · exact hr_dom v (by omega) hv_in X hX
          · rw [ite_eq_right hcond]
            refine ⟨hr_ok, hr_ge, fun v hv_lt hv_in X hX ↦ ?_⟩
            by_cases hvk : v.1 = k
            · have hveq : v = vk := Fin.ext hvk; subst hveq
              exact (hcond (hcond_iff.mpr hv_in)).elim
            · exact hr_dom v (by omega) hv_in X hX
      obtain ⟨h1, h2, h3⟩ := hloop wInt.length le_rfl
      exact ⟨h1, h2, fun v hv X hX ↦ h3 v (by omega) hv X hX⟩
    -- Induction over prefixes `List.range k` of `List.range m` for outer `Q` fold.
    have houter : ∀ k ≤ m,
        let r := (List.range k).foldl (fun acc Q ↦
          if isAnc ct.parents K.1 Q then dpBestForQ ct wInt st.1 st.2 K.1 Q acc else acc)
          (val0, sol0)
        CandOk r ∧ val0 ≤ r.1 ∧
        ∀ Q : Fin m, Q.1 < k → Q ∈ subtreeNodes hJT R K →
          ∀ v ∈ (bagFinset bag Q ∩ bagFinset bag K) \ parentBag hJT R K,
            ∀ X ⊆ (bagFinset bag Q \ parentBag hJT R K).erase v,
              dpObjective hJT wQ R K v X ≤ (r.1 : ℚ) := by
      intro k hk
      induction k with
      | zero => exact ⟨hinit_ok, le_rfl, fun Q hQ ↦ by omega⟩
      | succ k ih =>
        obtain ⟨hr_ok, hr_ge, hr_dom⟩ := ih (by omega)
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set cur := (List.range k).foldl (fun acc Q ↦
          if isAnc ct.parents K.1 Q then dpBestForQ ct wInt st.1 st.2 K.1 Q acc else acc)
          (val0, sol0)
        let Qk : Fin m := ⟨k, by omega⟩
        by_cases hanc : isAnc ct.parents K.1 k = true
        · rw [ite_eq_left hanc]
          have hQk_sub : Qk ∈ subtreeNodes hJT R K :=
            mem_subtreeNodes.mpr ((isAnc_iff hpar K Qk).mp hanc)
          obtain ⟨hb_ok, hb_ge, hb_dom⟩ := hbestQ Qk hQk_sub cur hr_ok
          refine ⟨hb_ok, le_trans hr_ge hb_ge, fun Q hQ_lt hQ_sub v hv X hX ↦ ?_⟩
          by_cases hQeq : Q.1 = k
          · have : Q = Qk := Fin.ext hQeq; subst this; exact hb_dom v hv X hX
          · exact (hr_dom Q (by omega) hQ_sub v hv X hX).trans (Nat.cast_le.mpr hb_ge)
        · rw [ite_eq_right hanc]
          refine ⟨hr_ok, hr_ge, fun Q hQ_lt hQ_sub v hv X hX ↦ ?_⟩
          by_cases hQeq : Q.1 = k
          · have : Q = Qk := Fin.ext hQeq; subst this
            exact (hanc ((isAnc_iff hpar K Qk).mpr (mem_subtreeNodes.mp hQ_sub))).elim
          · exact hr_dom Q (by omega) hQ_sub v hv X hX
    obtain ⟨hbest_ok, hbest_ge0, hbest_dom⟩ := houter m le_rfl
    set best := (List.range m).foldl (fun acc Q ↦
      if isAnc ct.parents K.1 Q then dpBestForQ ct wInt st.1 st.2 K.1 Q acc else acc)
      (val0, sol0)
    -- Match `best.1` against Equation (2) (`chordal_dp_recurrence`).
    have hbest_eq : (best.1 : ℚ) = subVal hJT wQ R K := by
      have hle : (best.1 : ℚ) ≤ subVal hJT wQ R K := by
        rw [subVal_eq, ← hbest_ok.2.2]
        exact setWeight_le_maxClusterWeightOn hbest_ok.1 hbest_ok.2.1
      have hge : subVal hJT wQ R K ≤ (best.1 : ℚ) := by
        rcases (chordal_dp_recurrence hJT wQ R K).2.2 with h1 | ⟨Q, hQ, v, hv, X, hX, h2⟩
        · rw [h1, ← hval0_eq]; exact Nat.cast_le.mpr hbest_ge0
        · rw [h2]; exact hbest_dom Q Q.2 hQ v hv X hX
      exact le_antisymm hle hge
    -- Assemble `DPTableInv` at threshold `K.1`.
    refine ⟨by simp [dpNodeStep, listSet_length, hval_len],
      by simp [dpNodeStep, listSet_length, hsol_len], fun M hKM ↦ ?_⟩
    unfold dpNodeStep
    dsimp only
    rw [listSet_getD, listSet_getD, hval_len, hsol_len]
    by_cases hMK : M = K
    · subst hMK
      simp only [M.2, and_self, ↓reduceIte]
      exact ⟨hbest_eq, hbest_ok.1, hbest_ok.2.1, hbest_ok.2.2⟩
    · have hMK_val : M.1 ≠ K.1 := fun h ↦ hMK (Fin.ext h)
      simp only [hMK_val, false_and, ↓reduceIte]
      exact hnode M (by omega)
  -- Run the reverse fold `m - 1, ..., 0`.
  have hrev_fold : ∀ k ≤ m,
      DPTableInv hpar hJT wInt (m - k)
        (((List.range m).reverse.take k).foldl (dpNodeStep ct wInt)
          (List.replicate m 0, List.replicate m (List.replicate wInt.length false))) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨by simp [m], by simp [m], fun K hK ↦ by omega⟩
    | succ k ih =>
      have hlen_rev : (List.range m).reverse.length = m := by simp [m]
      have htake : (List.range m).reverse.take (k + 1) =
          (List.range m).reverse.take k ++ [(List.range m).reverse[k]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      have hget_rev : (List.range m).reverse[k]'(by omega) = m - 1 - k := by
        rw [List.getElem_reverse]
        simp [m]
      rw [htake, hget_rev, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hprev := ih (by omega)
      have hidx : m - 1 - k + 1 = m - k := by omega
      have hK_lt : m - 1 - k < m := by omega
      have hnext := hstep ⟨m - 1 - k, hK_lt⟩ _ (hidx.symm ▸ hprev)
      have heq_sub : m - (k + 1) = m - 1 - k := by omega
      simpa only [heq_sub] using hnext
  have hfin := hrev_fold m le_rfl
  have htake_all : (List.range m).reverse.take m = (List.range m).reverse :=
    List.take_of_length_le (by simp [m])
  rw [htake_all, Nat.sub_self] at hfin
  obtain ⟨hval0, _, hsol0, hwt0⟩ := hfin.2.2 R (Nat.zero_le _)
  rw [subVal_root hJT wQ R] at hval0
  dsimp only [runCliqueTreeDP]
  exact ⟨hsol0, hwt0.trans hval0, hval0⟩

/-- Every single upward step `walkUp parents K o` yields `none`, `some K`, or an entry of
`parents`. -/
theorem walkUp_cases (parents : List (Option ℕ)) (K : ℕ) (o : Option ℕ) :
    walkUp parents K o = none ∨ walkUp parents K o = some K ∨ walkUp parents K o ∈ parents := by
  cases o with
  | none => exact .inl rfl
  | some x =>
    dsimp only [walkUp, Option.elim_some]
    split_ifs
    · exact .inr (.inl rfl)
    · by_cases hlt : x < parents.length
      · have hget : parents.getD x none = parents[x] := by simp [List.getD_eq_getElem?_getD, hlt]
        rw [hget]
        exact .inr (.inr (List.getElem_mem hlt))
      · have hnone : parents.getD x none = none := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
        exact .inl hnone

/-- Value and bit-vector length bounds for `dpCandidate`. -/
theorem dpCandidate_bounds (ct : CliqueTreeData) (wInt : List ℤ) (dpVal : List ℕ)
    (dpSol : List (List Bool)) (K Q v : ℕ) :
    (dpCandidate ct wInt dpVal dpSol K Q v).1 ≤ weightBound wInt ∧
      (dpCandidate ct wInt dpVal dpSol K Q v).2.length = wInt.length := by
  unfold dpCandidate
  dsimp only
  exact ⟨by rw [natMin_eq_min]; exact Nat.min_le_left _ _, by simp⟩

/-- Value and bit-vector length bounds preserved by `dpBestForQ`. -/
theorem dpBestForQ_bounds (ct : CliqueTreeData) (wInt : List ℤ) (dpVal : List ℕ)
    (dpSol : List (List Bool)) (K Q : ℕ) (init : ℕ × List Bool)
    (h1 : init.1 ≤ weightBound wInt) (h2 : init.2.length = wInt.length) :
    (dpBestForQ ct wInt dpVal dpSol K Q init).1 ≤ weightBound wInt ∧
      (dpBestForQ ct wInt dpVal dpSol K Q init).2.length = wInt.length := by
  unfold dpBestForQ
  have hgen : ∀ (l : List ℕ) (acc : ℕ × List Bool),
      acc.1 ≤ weightBound wInt ∧ acc.2.length = wInt.length →
      let r := l.foldl (fun a v ↦
        if (ct.bags.getD Q []).getD v false && (ct.bags.getD K []).getD v false &&
            !(parentBagBits ct K).getD v false then
          let cand := dpCandidate ct wInt dpVal dpSol K Q v
          if a.1 < cand.1 then cand else a
        else a) acc
      r.1 ≤ weightBound wInt ∧ r.2.length = wInt.length := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons v vs ih =>
      intro acc h
      dsimp only [List.foldl_cons]
      apply ih
      split_ifs
      · exact dpCandidate_bounds ct wInt dpVal dpSol K Q v
      · exact h
      · exact h
  exact hgen _ init ⟨h1, h2⟩

/-- Table-size, value-bound, and bit-vector-length invariants preserved by `dpNodeStep`. -/
theorem dpNodeStep_bounds (ct : CliqueTreeData) (wInt : List ℤ)
    (st : List ℕ × List (List Bool)) (K : ℕ)
    (h1 : st.1.length = ct.parents.length)
    (h2 : st.2.length = ct.parents.length)
    (h3 : ∀ x ∈ st.1, x ≤ weightBound wInt)
    (h4 : ∀ b ∈ st.2, b.length = wInt.length) :
    (dpNodeStep ct wInt st K).1.length = ct.parents.length ∧
      (dpNodeStep ct wInt st K).2.length = ct.parents.length ∧
      (∀ x ∈ (dpNodeStep ct wInt st K).1, x ≤ weightBound wInt) ∧
      (∀ b ∈ (dpNodeStep ct wInt st K).2, b.length = wInt.length) := by
  unfold dpNodeStep
  dsimp only
  have hbest_b : ∀ (l : List ℕ) (acc : ℕ × List Bool),
      acc.1 ≤ weightBound wInt ∧ acc.2.length = wInt.length →
      let r := l.foldl (fun a Q ↦
        if isAnc ct.parents K Q then dpBestForQ ct wInt st.1 st.2 K Q a else a) acc
      r.1 ≤ weightBound wInt ∧ r.2.length = wInt.length := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons Q Qs ih =>
      intro acc h
      dsimp only [List.foldl_cons]
      apply ih
      split_ifs
      · exact dpBestForQ_bounds ct wInt st.1 st.2 K Q acc h.1 h.2
      · exact h
  let chList := (List.range ct.parents.length).filter fun Z ↦ isChildBool ct.parents K Z
  let acc0 : ℕ × List Bool :=
    (natMin (weightBound wInt) ((chList.map fun Z ↦ st.1.getD Z 0).sum),
      (List.range wInt.length).map fun x ↦ chList.any fun Z ↦ (st.2.getD Z []).getD x false)
  have hbest := hbest_b (List.range ct.parents.length) acc0
    ⟨by dsimp only [acc0]; rw [natMin_eq_min]; exact Nat.min_le_left _ _, by simp [acc0]⟩
  refine ⟨by simp [listSet_length, h1], by simp [listSet_length, h2], ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hget : ∀ (l : List ℕ) (k : ℕ) (hk : k < l.length), l.getD k 0 = l[k] :=
      fun l k hk ↦ by simp [List.getD_eq_getElem?_getD, hk]
    rw [← hget _ i hi, listSet_getD]
    split_ifs
    · exact hbest.1
    · have hi' : i < st.1.length := by simpa [listSet_length] using hi
      exact h3 _ (by simp [List.getD_eq_getElem?_getD, hi'])
  · intro b hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have hget : ∀ (l : List (List Bool)) (k : ℕ) (hk : k < l.length), l.getD k [] = l[k] :=
      fun l k hk ↦ by simp [List.getD_eq_getElem?_getD, hk]
    rw [← hget _ i hi, listSet_getD]
    split_ifs
    · exact hbest.2
    · have hi' : i < st.2.length := by simpa [listSet_length] using hi
      exact h4 _ (by simp [List.getD_eq_getElem?_getD, hi'])

end CorrectnessProof

end Papers.arxiv_2604_20457
