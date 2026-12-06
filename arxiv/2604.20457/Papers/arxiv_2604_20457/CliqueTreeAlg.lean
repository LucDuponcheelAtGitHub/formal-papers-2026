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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Papers.arxiv_2604_20457.ChordalPEO

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Card

/-!
# Polynomial-Time Rooted Clique-Tree Construction

Given a chordal graph `adj : List (List Bool)` and a reversed perfect elimination ordering
`rpeo : List ℕ` (produced by `findRevPEO` in `ChordalPEO.lean`), this module constructs a rooted
clique tree (`CliqueTreeData`) with parent pointers `parents[0] = none` and `parents[i] = some p`
(`p < i`) for all `0 < i < m`, proves it yields an exact `SimpleGraph.IsJunctionTree` with
`m ≤ adj.length` bags (`buildCliqueTree_spec`), and certifies `ComputableInPolyTime`.

## Main definitions

* `CliqueTreeData`, `encCliqueTreeData`: rooted clique-tree data and its poly-time encoding.
* `bitsSubset`, `cliqueTreeStep`, `buildCliqueTree`: incremental clique-tree construction.
* `IsValidParentList`, `treeOfParents`: tree induced by strictly-decreasing parent pointers.

## Main results

* `treeOfParents_isTree`, `treeOfParents_treeParent`.
* `buildCliqueTree_spec`: exact `SimpleGraph.IsJunctionTree` soundness.
* `computableInPolyTime_buildCliqueTree`: polynomial-time computability.
-/

public section

namespace Papers.arxiv_2604_20457

open SimpleGraph Turing.MultiTapeTM

section RootedCliqueTreeBuilder

/-- Rooted clique tree represented by its bag bit-vectors and parent pointers (`parents[0] = none`
and `parents[i] = some p` with `p < i` for `i > 0`). -/
structure CliqueTreeData where
  /-- List of bag characteristic bit-vectors of length `n`, one per clique-tree node. -/
  bags : List (List Bool)
  /-- Parent-pointer list (`none` at root `0`, `some p` with `p < i` for `0 < i < m`). -/
  parents : List (Option ℕ)

/-- Polynomial-time binary/unary encoding of `CliqueTreeData` as `(bags, parents)`. -/
enc_structure encCliqueTreeData : CliqueTreeData where
  bags : (encList encBits),
  parents : (encList (encOption encUnary))

/-- Tests whether bit-vector `a` is a subset of bit-vector `b` over `0 .. n - 1`. -/
def bitsSubset (n : ℕ) (a b : List Bool) : Bool :=
  (List.range n).all fun i ↦ !a.getD i false || b.getD i false

theorem bitsSubset_iff {n : ℕ} {a b : List Bool} :
    bitsSubset n a b = true ↔ ∀ i < n, a.getD i false = true → b.getD i false = true := by
  simp only [bitsSubset, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h i hi ha
    rcases h i hi with haF | hb
    · exact (Bool.false_ne_true (haF.symm.trans ha)).elim
    · exact hb
  · intro h i hi
    by_cases ha : a.getD i false = true
    · exact .inr (h i hi ha)
    · exact .inl (Bool.eq_false_iff.mpr ha)

/-- One incremental insertion step of `v` into the clique tree for `inserted`. -/
def cliqueTreeStep (adj : List (List Bool)) (st : List Bool × CliqueTreeData) (v : ℕ) :
    List Bool × CliqueTreeData :=
  let n := adj.length
  let inserted' := bitsSet st.1 v true
  if st.2.bags.isEmpty then
    (inserted', ⟨[bitsSet (List.replicate n false) v true], [none]⟩)
  else
    let nb : List Bool := (List.range n).map fun x ↦ st.1.getD x false && adjEntry adj v x
    let newBag : List Bool := bitsSet nb v true
    let p : ℕ := ((List.range st.2.bags.length).find?
      fun i ↦ bitsSubset n nb (st.2.bags.getD i [])).getD 0
    if bitsSubset n (st.2.bags.getD p []) nb then
      (inserted', ⟨listSet st.2.bags p newBag, st.2.parents⟩)
    else
      (inserted', ⟨st.2.bags ++ [newBag], st.2.parents ++ [some p]⟩)

/-- Build a rooted clique tree from an adjacency matrix `adj` and a reversed PEO `rpeo`. -/
def buildCliqueTree (adj : List (List Bool)) (rpeo : List ℕ) : CliqueTreeData :=
  (rpeo.foldl (cliqueTreeStep adj) (List.replicate adj.length false, ⟨[], []⟩)).2

/-- Validity condition for a rooted parent-pointer list with root `0` and strictly smaller parents.
-/
structure IsValidParentList (parents : List (Option ℕ)) : Prop where
  pos : 0 < parents.length
  root_none : parents.getD 0 none = none
  parent_lt : ∀ i : ℕ, 0 < i → i < parents.length → ∃ p < i, parents.getD i none = some p

/-- Undirected graph induced by a parent-pointer list `parents`. -/
def treeOfParents (parents : List (Option ℕ)) : SimpleGraph (Fin parents.length) where
  Adj i j := i ≠ j ∧ (parents.getD i.1 none = some j.1 ∨ parents.getD j.1 none = some i.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem treeOfParents_adj_iff (parents : List (Option ℕ)) (i j : Fin parents.length) :
    (treeOfParents parents).Adj i j ↔
      i ≠ j ∧ (parents.getD i.1 none = some j.1 ∨ parents.getD j.1 none = some i.1) := by
  rfl

/-- Existence of a canonical upward path from root `0` to node `i` in `treeOfParents parents`. -/
private lemma exists_upWalkOfParents {parents : List (Option ℕ)}
    (hpar : IsValidParentList parents) (i : Fin parents.length) :
    ∃ w : (treeOfParents parents).Walk ⟨0, hpar.pos⟩ i,
      w.IsPath ∧ ∀ v ∈ w.support, v.1 ≤ i.1 := by
  induction hi : i.1 using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    by_cases hk0 : k = 0
    · have hi_eq : i = ⟨0, hpar.pos⟩ := Fin.ext (hi.trans hk0)
      subst hi_eq
      exact ⟨.nil, Walk.IsPath.nil, by simp⟩
    · have hpos : 0 < i.1 := by omega
      obtain ⟨p, hp_lt, hp_eq⟩ := hpar.parent_lt i.1 hpos i.2
      have hplt_len : p < parents.length := lt_trans hp_lt i.2
      obtain ⟨wp, hwp_path, hwp_le⟩ := ih p (by omega) ⟨p, hplt_len⟩ rfl
      have hadj : (treeOfParents parents).Adj ⟨p, hplt_len⟩ i :=
        ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, .inr hp_eq⟩
      refine ⟨wp.concat hadj,
        hwp_path.concat (fun hmem ↦ by have := hwp_le i hmem; omega) hadj,
        fun v hv ↦ ?_⟩
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv' | rfl
      · have := hwp_le v hv'; omega
      · omega

/-- Every valid parent-pointer list defines a tree (`SimpleGraph.IsTree`). -/
theorem treeOfParents_isTree {parents : List (Option ℕ)} (hpar : IsValidParentList parents) :
    (treeOfParents parents).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have : Nonempty (Fin parents.length) := ⟨⟨0, hpar.pos⟩⟩
  have hconn : (treeOfParents parents).Connected :=
    ⟨fun u v ↦ by
      obtain ⟨wu, _, _⟩ := exists_upWalkOfParents hpar u
      obtain ⟨wv, _, _⟩ := exists_upWalkOfParents hpar v
      exact ⟨wu.reverse.append wv⟩⟩
  refine ⟨hconn, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  let f : {i : Fin parents.length // 0 < i.1} → (treeOfParents parents).edgeSet := fun i ↦
    let h := hpar.parent_lt i.1.1 i.2 i.1.2
    let p := Classical.choose h
    let hp := Classical.choose_spec h
    ⟨s(i.1, ⟨p, lt_trans hp.1 i.1.2⟩),
      ⟨fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega, .inl hp.2⟩⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro a b hab
      have hsym : s(a.1, (⟨Classical.choose (hpar.parent_lt a.1.1 a.2 a.1.2), _⟩ :
            Fin parents.length)) =
          s(b.1, (⟨Classical.choose (hpar.parent_lt b.1.1 b.2 b.1.2), _⟩ :
            Fin parents.length)) :=
        congrArg Subtype.val hab
      have ha_lt := (Classical.choose_spec (hpar.parent_lt a.1.1 a.2 a.1.2)).1
      have hb_lt := (Classical.choose_spec (hpar.parent_lt b.1.1 b.2 b.1.2)).1
      rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Subtype.ext h1
      · have h1v := congrArg Fin.val h1
        have h2v := congrArg Fin.val h2
        dsimp at h1v h2v; omega
    · rintro ⟨e, he⟩
      induction e with | h u v =>
      rcases he with ⟨hne, huv | hvu⟩
      · have hu0 : 0 < u.1 := by
          by_contra h0
          have hu_eq : u.1 = 0 := by omega
          rw [hu_eq, hpar.root_none] at huv
          cases huv
        refine ⟨⟨u, hu0⟩, Subtype.ext ?_⟩
        have hspec := (Classical.choose_spec (hpar.parent_lt u.1 hu0 u.2)).2
        have hp_eq : Classical.choose (hpar.parent_lt u.1 hu0 u.2) = v.1 :=
          Option.some.inj (hspec.symm.trans huv)
        change s(u, (⟨Classical.choose (hpar.parent_lt u.1 hu0 u.2), _⟩ : Fin parents.length)) =
          s(u, v)
        exact congrArg (s(u, ·)) (Fin.ext hp_eq)
      · have hv0 : 0 < v.1 := by
          by_contra h0
          have hv_eq : v.1 = 0 := by omega
          rw [hv_eq, hpar.root_none] at hvu
          cases hvu
        refine ⟨⟨v, hv0⟩, Subtype.ext ?_⟩
        have hspec := (Classical.choose_spec (hpar.parent_lt v.1 hv0 v.2)).2
        have hp_eq : Classical.choose (hpar.parent_lt v.1 hv0 v.2) = u.1 :=
          Option.some.inj (hspec.symm.trans hvu)
        change s(v, (⟨Classical.choose (hpar.parent_lt v.1 hv0 v.2), _⟩ : Fin parents.length)) =
          s(u, v)
        exact (congrArg (s(v, ·))
          (Fin.ext hp_eq :
            (⟨Classical.choose (hpar.parent_lt v.1 hv0 v.2), _⟩ : Fin parents.length) = u)).trans
          Sym2.eq_swap
  rw [← Fintype.card_of_bijective hf_bij]
  have hsub_card : Fintype.card {i : Fin parents.length // 0 < i.1} + 1 = parents.length := by
    have hsplit := Fintype.card_subtype_compl (fun i : Fin parents.length ↦ 0 < i.1)
    have hzero : Fintype.card {i : Fin parents.length // ¬ 0 < i.1} = 1 := by
      refine Fintype.card_eq_one_iff.mpr ⟨⟨⟨0, hpar.pos⟩, by simp⟩, fun ⟨j, hj⟩ ↦ ?_⟩
      exact Subtype.ext (Fin.ext (by dsimp at hj ⊢; omega))
    rw [Fintype.card_fin] at hsplit
    omega
  exact hsub_card

/-- In `treeOfParents parents` rooted at `0`, the tree parent of every nonzero node `i` is the
node stored in `parents[i]`. -/
theorem treeOfParents_treeParent {parents : List (Option ℕ)} (hpar : IsValidParentList parents)
    {i : Fin parents.length} (hi : i ≠ ⟨0, hpar.pos⟩) {p : ℕ}
    (hp : parents.getD i.1 none = some p) :
    ∃ hp_lt : p < parents.length,
      (treeOfParents_isTree hpar).treeParent ⟨0, hpar.pos⟩ i = ⟨p, hp_lt⟩ := by
  have hi_pos : 0 < i.1 := by
    by_contra h0; exact hi (Fin.ext (by dsimp; omega))
  obtain ⟨p', hp'_lt, hp'_eq⟩ := hpar.parent_lt i.1 hi_pos i.2
  have hpp' : p = p' := Option.some.inj (hp.symm.trans hp'_eq)
  subst hpp'
  have hp_len : p < parents.length := lt_trans hp'_lt i.2
  refine ⟨hp_len, ?_⟩
  let hT := treeOfParents_isTree hpar
  obtain ⟨wp, hwp_path, hwp_le⟩ := exists_upWalkOfParents hpar ⟨p, hp_len⟩
  have hadj : (treeOfParents parents).Adj ⟨p, hp_len⟩ i :=
    ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, .inr hp⟩
  have hwi_path : (wp.concat hadj).IsPath :=
    hwp_path.concat (fun hmem ↦ by have := hwp_le i hmem; dsimp at this; omega) hadj
  have huniq : hT.uniquePath ⟨0, hpar.pos⟩ i = wp.concat hadj :=
    (hT.existsUnique_path ⟨0, hpar.pos⟩ i).unique (hT.uniquePath_isPath _ _) hwi_path
  have hchild : hT.IsChild ⟨0, hpar.pos⟩ ⟨p, hp_len⟩ i := by
    rw [SimpleGraph.IsTree.isChild_def]
    refine ⟨hadj, ?_⟩
    rw [SimpleGraph.IsTree.isAncestor_def, huniq, Walk.support_concat, List.mem_append,
      List.mem_singleton]
    exact .inl wp.end_mem_support
  exact hT.isAncestor_treeParent_of_isChild hchild

/-- Inductive invariant for `buildCliqueTree` after inserting a prefix `consumed` of `rpeo`. -/
private def CliqueTreeInv (adj : List (List Bool)) (consumed : List ℕ)
    (st : List Bool × CliqueTreeData) : Prop :=
  st.1.length = adj.length ∧
  (∀ x < adj.length, st.1.getD x false = true ↔ x ∈ consumed) ∧
  st.2.bags.length = st.2.parents.length ∧
  st.2.bags.length ≤ consumed.length ∧
  (∀ b ∈ st.2.bags, b.length = adj.length) ∧
  (consumed = [] → st.2.bags = [] ∧ st.2.parents = []) ∧
  (consumed ≠ [] →
    IsValidParentList st.2.parents ∧
    (∀ i < st.2.bags.length,
      (∀ x < adj.length, (st.2.bags.getD i []).getD x false = true → x ∈ consumed) ∧
      (∀ u v : Fin adj.length,
        (st.2.bags.getD i []).getD u.1 false = true →
        (st.2.bags.getD i []).getD v.1 false = true →
        u ≠ v → (graphOfAdj adj).Adj u v) ∧
      (∀ y : Fin adj.length, y.1 ∈ consumed →
        (st.2.bags.getD i []).getD y.1 false = false →
        ∃ z : Fin adj.length, (st.2.bags.getD i []).getD z.1 false = true ∧
          ¬ (graphOfAdj adj).Adj y z)) ∧
    (∀ i < st.2.bags.length, ∀ j < st.2.bags.length,
      (∀ x < adj.length, (st.2.bags.getD i []).getD x false =
        (st.2.bags.getD j []).getD x false) → i = j) ∧
    (∀ C : Finset (Fin adj.length),
      (∀ u ∈ C, u.1 ∈ consumed) → (graphOfAdj adj).IsClique (C : Set (Fin adj.length)) →
      ∃ i < st.2.bags.length, ∀ u ∈ C, (st.2.bags.getD i []).getD u.1 false = true) ∧
    (∀ x < adj.length, ∀ i < st.2.bags.length,
      (st.2.bags.getD i []).getD x false = true →
      (∃ j < i, (st.2.bags.getD j []).getD x false = true) →
      ∃ p < i, st.2.parents.getD i none = some p ∧
        (st.2.bags.getD p []).getD x false = true))

private lemma cliqueTreeInv_step {adj : List (List Bool)} (hvalid : IsValidAdjMatrix adj)
    {rpeo : List ℕ} (hrpeo : IsRevPEO adj rpeo)
    {consumed : List ℕ} {v : ℕ} (hpref : consumed ++ [v] <+: rpeo)
    {st : List Bool × CliqueTreeData} (hinv : CliqueTreeInv adj consumed st) :
    CliqueTreeInv adj (consumed ++ [v]) (cliqueTreeStep adj st v) := by
  rcases hrpeo with ⟨hr_len, hr_nod, hr_lt, hr_cl⟩
  rcases hinv with ⟨hins_len, hins_iff, hbp_len, hbm_le, hbag_len, hempty, hne⟩
  have hv_mem_rpeo : v ∈ rpeo := hpref.subset (by simp)
  have hv_lt : v < adj.length := hr_lt v hv_mem_rpeo
  have hv_notMem : v ∉ consumed := by
    have hnod_pre : (consumed ++ [v]).Nodup := hr_nod.sublist hpref.sublist
    rw [List.nodup_append] at hnod_pre
    intro hvm
    exact hnod_pre.2.2 v hvm v (by simp) rfl
  have hv_nb_cl : ∀ u w : Fin adj.length,
      u.1 ∈ consumed → w.1 ∈ consumed → u ≠ w →
      (graphOfAdj adj).Adj ⟨v, hv_lt⟩ u → (graphOfAdj adj).Adj ⟨v, hv_lt⟩ w →
      (graphOfAdj adj).Adj u w := by
    intro u w hu hw huw hvu hvw
    obtain ⟨t, ht⟩ := hpref
    subst ht
    obtain ⟨ia, hia_lt, hia_eq⟩ := List.getElem_of_mem hu
    obtain ⟨ib, hib_lt, hib_eq⟩ := List.getElem_of_mem hw
    have hic : consumed.length < (consumed ++ [v] ++ t).length := by simp
    have hvc : (consumed ++ [v] ++ t)[consumed.length]'hic = v := by
      rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl]
      simp
    have hia_r : (consumed ++ [v] ++ t)[ia]'(by simp; omega) = u.1 := by
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hia_lt, hia_eq]
    have hib_r : (consumed ++ [v] ++ t)[ib]'(by simp; omega) = w.1 := by
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hib_lt, hib_eq]
    have hiab : ia ≠ ib := by
      intro h; subst h; exact huw (Fin.ext (hia_eq.symm.trans hib_eq))
    have h1 : adjEntry adj (consumed ++ [v] ++ t)[consumed.length]
        (consumed ++ [v] ++ t)[ia] = true := by
      rw [hvc, hia_r]; exact (graphOfAdj_adj_iff hvalid).mp hvu
    have h2 : adjEntry adj (consumed ++ [v] ++ t)[consumed.length]
        (consumed ++ [v] ++ t)[ib] = true := by
      rw [hvc, hib_r]; exact (graphOfAdj_adj_iff hvalid).mp hvw
    have h3 := hr_cl consumed.length ia ib hic hia_lt hib_lt hiab h1 h2
    rw [hia_r, hib_r] at h3
    exact (graphOfAdj_adj_iff hvalid).mpr h3
  have hins'_len : (bitsSet st.1 v true).length = adj.length := by rw [bitsSet_length, hins_len]
  have hins'_iff : ∀ x < adj.length,
      (bitsSet st.1 v true).getD x false = true ↔ x ∈ consumed ++ [v] := by
    intro x hx
    rw [bitsSet_getD, hins_len, List.mem_append, List.mem_singleton]
    by_cases hxv : x = v
    · subst hxv; simp [hv_lt]
    · simp only [hxv, false_and, ↓reduceIte, or_false, hins_iff x hx]
  unfold cliqueTreeStep
  dsimp only
  by_cases hcons : consumed = []
  · obtain ⟨hb_nil, hp_nil⟩ := hempty hcons
    simp only [hb_nil, List.isEmpty_nil, ↓reduceIte]
    refine ⟨hins'_len, hins'_iff, rfl, by simp [hcons], ?_, by simp, fun _ ↦ ?_⟩
    · intro b hb
      simp only [List.mem_singleton] at hb
      subst hb; simp [bitsSet_length]
    · have hbag0_getD : ∀ x < adj.length,
          ([bitsSet (List.replicate adj.length false) v true].getD 0 []).getD x false = true ↔
            x = v := by
        intro x hx
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
        rw [← List.getD_eq_getElem?_getD, bitsSet_getD, List.length_replicate]
        by_cases hxv : x = v
        · subst hxv; simp [hv_lt]
        · simp [hxv, List.getD_eq_getElem?_getD, hx]
      refine ⟨⟨by simp, by simp, fun i hi hlt ↦ by simp at hlt; omega⟩, ?_, ?_, ?_, ?_⟩
      · intro i hi
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0
        refine ⟨fun x hx hx0 ↦ ?_, fun u w hu hw huw ↦ ?_, fun y hy hyF ↦ ?_⟩
        · rw [(hbag0_getD x hx).mp hx0]; simp
        · have hu' := (hbag0_getD u.1 u.2).mp hu
          have hw' := (hbag0_getD w.1 w.2).mp hw
          exact (huw (Fin.ext (hu'.trans hw'.symm))).elim
        · rw [hcons, List.nil_append, List.mem_singleton] at hy
          have hT := (hbag0_getD y.1 y.2).mpr hy
          rw [hT] at hyF; exact (Bool.false_ne_true hyF.symm).elim
      · intro i hi j hj _
        simp at hi hj; omega
      · intro C hC _
        refine ⟨0, by simp, fun u hu ↦ (hbag0_getD u.1 u.2).mpr ?_⟩
        have := hC u hu; rw [hcons, List.nil_append, List.mem_singleton] at this; exact this
      · intro x _ i hi _ ⟨j, hj, _⟩
        simp at hi; omega
  · obtain ⟨hpar, hmax, hinj, hcov, hrun⟩ := hne hcons
    have hbags_ne : st.2.bags.isEmpty = false := by
      rw [List.isEmpty_eq_false_iff]
      intro hnil
      rw [hnil] at hbp_len
      simp at hbp_len
      have := hpar.pos; omega
    simp only [hbags_ne, Bool.false_eq_true, ↓reduceIte]
    set nb : List Bool := (List.range adj.length).map fun x ↦ st.1.getD x false && adjEntry adj v x
    set newBag : List Bool := bitsSet nb v true
    have hnb_len : nb.length = adj.length := by simp [nb]
    have hnewBag_len : newBag.length = adj.length := by simp [newBag, bitsSet_length, hnb_len]
    have hnb_getD : ∀ x < adj.length,
        nb.getD x false = true ↔ x ∈ consumed ∧ adjEntry adj v x = true := by
      intro x hx
      dsimp only [nb]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hx,
        Option.map_some, Option.getD_some, Bool.and_eq_true, hins_iff x hx]
    have hnewBag_getD : ∀ x < adj.length,
        newBag.getD x false = true ↔ x = v ∨ (x ∈ consumed ∧ adjEntry adj v x = true) := by
      intro x hx
      simp only [newBag, bitsSet_getD, hnb_len]
      by_cases hxv : x = v
      · subst hxv; simp [hv_lt]
      · simp only [hxv, false_and, ↓reduceIte, false_or, hnb_getD x hx]
    let Sfin : Finset (Fin adj.length) :=
      Finset.univ.filter fun x ↦ nb.getD x.1 false = true
    have hSfin_sub : ∀ u ∈ Sfin, u.1 ∈ consumed := fun u hu ↦
      ((hnb_getD u.1 u.2).mp (Finset.mem_filter.mp hu).2).1
    have hSfin_cl : (graphOfAdj adj).IsClique (Sfin : Set (Fin adj.length)) := by
      intro u hu w hw huw
      have hu' := (hnb_getD u.1 u.2).mp (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
      have hw' := (hnb_getD w.1 w.2).mp (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
      exact hv_nb_cl u w hu'.1 hw'.1 huw
        ((graphOfAdj_adj_iff hvalid).mpr hu'.2) ((graphOfAdj_adj_iff hvalid).mpr hw'.2)
    obtain ⟨p₀, hp₀_lt, hp₀_cov⟩ := hcov Sfin hSfin_sub hSfin_cl
    have hp₀_sub : bitsSubset adj.length nb (st.2.bags.getD p₀ []) = true := by
      rw [bitsSubset_iff]
      intro x hx hxb
      exact hp₀_cov ⟨x, hx⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxb⟩)
    have hfind_isSome : ∃ p < st.2.bags.length,
        ((List.range st.2.bags.length).find?
          fun i ↦ bitsSubset adj.length nb (st.2.bags.getD i [])) = some p ∧
        bitsSubset adj.length nb (st.2.bags.getD p []) = true := by
      cases hfind : (List.range st.2.bags.length).find?
          fun i ↦ bitsSubset adj.length nb (st.2.bags.getD i []) with
      | none =>
        have hfalse := List.find?_eq_none.mp hfind p₀ (List.mem_range.mpr hp₀_lt)
        exact (hfalse hp₀_sub).elim
      | some p =>
        exact ⟨p, List.mem_range.mp (List.mem_of_find?_eq_some hfind), rfl,
          List.find?_some (p := fun i ↦ bitsSubset adj.length nb (st.2.bags.getD i [])) hfind⟩
    obtain ⟨p, hp_lt, hp_find, hp_sub⟩ := hfind_isSome
    have hp_val : (((List.range st.2.bags.length).find?
        fun i ↦ bitsSubset adj.length nb (st.2.bags.getD i [])).getD 0) = p := by
      rw [hp_find]; rfl
    have hp_sub_iff : ∀ x < adj.length, nb.getD x false = true →
        (st.2.bags.getD p []).getD x false = true :=
      bitsSubset_iff.mp hp_sub
    have hnewBag_max :
        (∀ x < adj.length, newBag.getD x false = true → x ∈ consumed ++ [v]) ∧
        (∀ u w : Fin adj.length,
          newBag.getD u.1 false = true → newBag.getD w.1 false = true → u ≠ w →
          (graphOfAdj adj).Adj u w) ∧
        (∀ y : Fin adj.length, y.1 ∈ consumed ++ [v] → newBag.getD y.1 false = false →
          ∃ z : Fin adj.length, newBag.getD z.1 false = true ∧ ¬ (graphOfAdj adj).Adj y z) := by
      refine ⟨?_, ?_, ?_⟩
      · intro x hx hxb
        rcases (hnewBag_getD x hx).mp hxb with rfl | ⟨hxc, _⟩
        · simp
        · exact List.mem_append_left _ hxc
      · intro u w hu hw huw
        rcases (hnewBag_getD u.1 u.2).mp hu with hu_v | hu_c
        · rcases (hnewBag_getD w.1 w.2).mp hw with hw_v | hw_c
          · exact (huw (Fin.ext (hu_v.trans hw_v.symm))).elim
          · have : u = ⟨v, hv_lt⟩ := Fin.ext hu_v
            rw [this]; exact (graphOfAdj_adj_iff hvalid).mpr hw_c.2
        · rcases (hnewBag_getD w.1 w.2).mp hw with hw_v | hw_c
          · have : w = ⟨v, hv_lt⟩ := Fin.ext hw_v
            rw [this]; exact ((graphOfAdj_adj_iff hvalid).mpr hu_c.2).symm
          · exact hv_nb_cl u w hu_c.1 hw_c.1 huw
              ((graphOfAdj_adj_iff hvalid).mpr hu_c.2) ((graphOfAdj_adj_iff hvalid).mpr hw_c.2)
      · intro y hy hyF
        refine ⟨⟨v, hv_lt⟩, (hnewBag_getD v hv_lt).mpr (.inl rfl), fun hadj ↦ ?_⟩
        rcases List.mem_append.mp hy with hyc | hyv
        · have hT := (hnewBag_getD y.1 y.2).mpr
            (.inr ⟨hyc, (graphOfAdj_adj_iff hvalid).mp hadj.symm⟩)
          rw [hT] at hyF; exact Bool.false_ne_true hyF.symm
        · have hy_eq : y.1 = v := List.mem_singleton.mp hyv
          exact hadj.ne (Fin.ext hy_eq)
    have holdBag_max : ∀ j < st.2.bags.length,
        ¬ (∀ x < adj.length, (st.2.bags.getD j []).getD x false = true →
            nb.getD x false = true) →
        (∀ x < adj.length, (st.2.bags.getD j []).getD x false = true → x ∈ consumed ++ [v]) ∧
        (∀ u w : Fin adj.length,
          (st.2.bags.getD j []).getD u.1 false = true →
          (st.2.bags.getD j []).getD w.1 false = true → u ≠ w →
          (graphOfAdj adj).Adj u w) ∧
        (∀ y : Fin adj.length, y.1 ∈ consumed ++ [v] →
          (st.2.bags.getD j []).getD y.1 false = false →
          ∃ z : Fin adj.length, (st.2.bags.getD j []).getD z.1 false = true ∧
            ¬ (graphOfAdj adj).Adj y z) := by
      intro j hj hnotSub
      obtain ⟨hj_sub, hj_cl, hj_max⟩ := hmax j hj
      refine ⟨fun x hx hxj ↦ List.mem_append_left _ (hj_sub x hx hxj), hj_cl, fun y hy hyF ↦ ?_⟩
      rcases List.mem_append.mp hy with hyc | hyv
      · exact hj_max y hyc hyF
      · have hyv' : y = ⟨v, hv_lt⟩ := Fin.ext (List.mem_singleton.mp hyv)
        subst hyv'
        push Not at hnotSub
        obtain ⟨z, hz_lt, hzj, hznF⟩ := hnotSub
        refine ⟨⟨z, hz_lt⟩, hzj, fun hadj ↦ ?_⟩
        have hz_nb := (hnb_getD z hz_lt).mpr
          ⟨hj_sub z hz_lt hzj, (graphOfAdj_adj_iff hvalid).mp hadj⟩
        exact hznF hz_nb
    rw [hp_val]
    split_ifs with hsub_p
    · have hp_eq_nb : ∀ x < adj.length,
          (st.2.bags.getD p []).getD x false = true ↔ nb.getD x false = true :=
        fun x hx ↦ ⟨bitsSubset_iff.mp hsub_p x hx, hp_sub_iff x hx⟩
      refine ⟨hins'_len, hins'_iff, ?_, ?_, ?_, by simp, fun _ ↦ ?_⟩
      · simp [listSet_length, hbp_len]
      · simp [listSet_length]; omega
      · intro b hb
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
        have hget : (listSet st.2.bags p newBag).getD i [] =
            (listSet st.2.bags p newBag)[i] := by
          simp [List.getD_eq_getElem?_getD, hi]
        rw [← hget, listSet_getD]
        split_ifs with h
        · exact hnewBag_len
        · have hi' : i < st.2.bags.length := by simpa [listSet_length] using hi
          have hmem : st.2.bags.getD i [] ∈ st.2.bags := by
            simp [List.getD_eq_getElem?_getD, hi']
          exact hbag_len _ hmem
      · refine ⟨hpar, ?_, ?_, ?_, ?_⟩
        · intro i hi
          rw [listSet_length] at hi
          rw [listSet_getD]
          by_cases hip : i = p
          · subst hip
            simp only [hp_lt, and_self, ↓reduceIte]
            exact hnewBag_max
          · simp only [hip, false_and, ↓reduceIte]
            refine holdBag_max i hi fun hsub_i ↦ hip ?_
            refine hinj i hi p hp_lt fun x hx ↦ ?_
            cases hix : (st.2.bags.getD i []).getD x false with
            | true => exact ((hp_eq_nb x hx).mpr (hsub_i x hx hix)).symm
            | false =>
              symm
              rw [Bool.eq_false_iff]
              intro hpx
              obtain ⟨z, hzi, hnz⟩ := (hmax i hi).2.2 ⟨x, hx⟩ ((hmax p hp_lt).1 x hx hpx) hix
              have hzp : (st.2.bags.getD p []).getD z.1 false = true :=
                (hp_eq_nb z.1 z.2).mpr (hsub_i z.1 z.2 hzi)
              have hxz : (⟨x, hx⟩ : Fin adj.length) ≠ z := fun heq ↦ by
                have := congrArg Fin.val heq; subst this
                rw [hzi] at hix; exact Bool.false_ne_true hix.symm
              exact hnz ((hmax p hp_lt).2.1 ⟨x, hx⟩ z hpx hzp hxz)
        · intro i hi j hj heq
          rw [listSet_length] at hi hj
          have hv_only_p : ∀ k < st.2.bags.length,
              ((listSet st.2.bags p newBag).getD k []).getD v false = true ↔ k = p := by
            intro k hk
            rw [listSet_getD]
            by_cases hkp : k = p
            · subst hkp
              simp only [hp_lt, and_self, ↓reduceIte, iff_true]
              exact (hnewBag_getD v hv_lt).mpr (.inl rfl)
            · simp only [hkp, false_and, ↓reduceIte, iff_false]
              intro hvk
              exact hv_notMem ((hmax k hk).1 v hv_lt hvk)
          by_cases hip : i = p
          · subst hip
            have hvj : ((listSet st.2.bags i newBag).getD j []).getD v false = true := by
              rw [← heq v hv_lt]; exact (hv_only_p i hi).mpr rfl
            exact ((hv_only_p j hj).mp hvj).symm
          · by_cases hjp : j = p
            · subst hjp
              have hvi : ((listSet st.2.bags j newBag).getD i []).getD v false = true := by
                rw [heq v hv_lt]; exact (hv_only_p j hj).mpr rfl
              exact (hv_only_p i hi).mp hvi
            · refine hinj i hi j hj fun x hx ↦ ?_
              have h := heq x hx
              rw [listSet_getD, listSet_getD] at h
              simpa [hip, hjp] using h
        · intro C hC hC_cl
          by_cases hvC : ⟨v, hv_lt⟩ ∈ C
          · refine ⟨p, by rw [listSet_length]; exact hp_lt, fun u hu ↦ ?_⟩
            rw [listSet_getD]; simp only [hp_lt, and_self, ↓reduceIte]
            by_cases huv : u = ⟨v, hv_lt⟩
            · subst huv; exact (hnewBag_getD v hv_lt).mpr (.inl rfl)
            · have huc : u.1 ∈ consumed := by
                rcases List.mem_append.mp (hC u hu) with h | h
                · exact h
                · exact (huv (Fin.ext (List.mem_singleton.mp h))).elim
              exact (hnewBag_getD u.1 u.2).mpr
                (.inr ⟨huc, (graphOfAdj_adj_iff hvalid).mp (hC_cl hvC hu (Ne.symm huv))⟩)
          · have hC_old : ∀ u ∈ C, u.1 ∈ consumed := fun u hu ↦ by
              rcases List.mem_append.mp (hC u hu) with h | h
              · exact h
              · have hu_eq : u = ⟨v, hv_lt⟩ := Fin.ext (List.mem_singleton.mp h)
                exact (hvC (hu_eq ▸ hu)).elim
            obtain ⟨q, hq_lt, hq_cov⟩ := hcov C hC_old hC_cl
            refine ⟨q, by rw [listSet_length]; exact hq_lt, fun u hu ↦ ?_⟩
            rw [listSet_getD]
            by_cases hqp : q = p
            · subst hqp
              simp only [hp_lt, and_self, ↓reduceIte]
              exact (hnewBag_getD u.1 u.2).mpr
                (.inr ((hnb_getD u.1 u.2).mp ((hp_eq_nb u.1 u.2).mp (hq_cov u hu))))
            · simp only [hqp, false_and, ↓reduceIte]
              exact hq_cov u hu
        · intro x hx i hi hxi ⟨j, hji, hxj⟩
          rw [listSet_length] at hi
          by_cases hxv : x = v
          · subst hxv
            have hkp : ∀ k < st.2.bags.length,
                ((listSet st.2.bags p newBag).getD k []).getD x false = true → k = p := by
              intro k hk hvk
              rw [listSet_getD] at hvk
              by_cases h : k = p
              · exact h
              · simp only [h, false_and, ↓reduceIte] at hvk
                exact (hv_notMem ((hmax k hk).1 x hv_lt hvk)).elim
            have hi_eq := hkp i hi hxi
            have hj_eq := hkp j (lt_trans hji hi) hxj
            omega
          · have hsame : ∀ k < st.2.bags.length,
                ((listSet st.2.bags p newBag).getD k []).getD x false = true ↔
                  (st.2.bags.getD k []).getD x false = true := by
              intro k hk
              rw [listSet_getD]
              by_cases hkp : k = p
              · subst hkp
                simp only [hp_lt, and_self, ↓reduceIte, hnewBag_getD x hx, hxv, false_or,
                  ← hnb_getD x hx, hp_eq_nb x hx]
              · simp [hkp]
            obtain ⟨q, hq_lt, hq_par, hq_mem⟩ := hrun x hx i hi ((hsame i hi).mp hxi)
              ⟨j, hji, (hsame j (lt_trans hji hi)).mp hxj⟩
            exact ⟨q, hq_lt, hq_par, (hsame q (lt_trans hq_lt hi)).mpr hq_mem⟩
    · let m := st.2.bags.length
      have hget_append_bag : ∀ k < m + 1,
          (st.2.bags ++ [newBag]).getD k [] = if k = m then newBag else st.2.bags.getD k [] := by
        intro k hk
        simp only [List.getD_eq_getElem?_getD]
        by_cases hkm : k = m
        · subst hkm
          rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
            Option.getD_some]; simp
        · rw [List.getElem?_append_left (by omega)]; simp [hkm]
      have hget_append_par : ∀ k < m + 1,
          (st.2.parents ++ [some p]).getD k none =
            if k = m then some p else st.2.parents.getD k none := by
        intro k hk
        simp only [List.getD_eq_getElem?_getD]
        by_cases hkm : k = m
        · subst hkm
          rw [List.getElem?_append_right (by omega), ← hbp_len, Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]; simp
        · rw [List.getElem?_append_left (by omega)]; simp [hkm]
      refine ⟨hins'_len, hins'_iff, ?_, ?_, ?_, by simp, fun _ ↦ ?_⟩
      · simp [hbp_len]
      · simp; omega
      · intro b hb
        rcases List.mem_append.mp hb with hb1 | hb2
        · exact hbag_len b hb1
        · rw [List.mem_singleton.mp hb2]; exact hnewBag_len
      · have hpar' : IsValidParentList (st.2.parents ++ [some p]) := by
          refine ⟨by simp, ?_, fun i hi hlt ↦ ?_⟩
          · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hpar.pos,
              ← List.getD_eq_getElem?_getD]
            exact hpar.root_none
          · simp only [List.length_append, List.length_singleton] at hlt
            rw [hget_append_par i (by omega)]
            by_cases him : i = m
            · subst him; exact ⟨p, hp_lt, by simp⟩
            · simp only [him, ↓reduceIte]
              exact hpar.parent_lt i hi (by omega)
        refine ⟨hpar', ?_, ?_, ?_, ?_⟩
        · intro i hi
          simp only [List.length_append, List.length_singleton] at hi
          rw [hget_append_bag i hi]
          by_cases him : i = m
          · subst him
            simp only [↓reduceIte]
            exact hnewBag_max
          · simp only [him, ↓reduceIte]
            refine holdBag_max i (by omega) fun hsub_i ↦ hsub_p ?_
            have hip : i = p := by
              refine hinj i (by omega) p hp_lt fun x hx ↦ ?_
              cases hix : (st.2.bags.getD i []).getD x false with
              | true => exact (hp_sub_iff x hx (hsub_i x hx hix)).symm
              | false =>
                symm
                rw [Bool.eq_false_iff]
                intro hpx
                obtain ⟨z, hzi, hnz⟩ := (hmax i (by omega)).2.2 ⟨x, hx⟩
                  ((hmax p hp_lt).1 x hx hpx) hix
                have hzp := hp_sub_iff z.1 z.2 (hsub_i z.1 z.2 hzi)
                have hxz : (⟨x, hx⟩ : Fin adj.length) ≠ z := fun heq ↦ by
                  have := congrArg Fin.val heq; subst this
                  rw [hzi] at hix; exact Bool.false_ne_true hix.symm
                exact hnz ((hmax p hp_lt).2.1 ⟨x, hx⟩ z hpx hzp hxz)
            subst hip
            exact bitsSubset_iff.mpr hsub_i
        · intro i hi j hj heq
          simp only [List.length_append, List.length_singleton] at hi hj
          have hv_only_m : ∀ k < m + 1,
              ((st.2.bags ++ [newBag]).getD k []).getD v false = true ↔ k = m := by
            intro k hk
            rw [hget_append_bag k hk]
            by_cases hkm : k = m
            · subst hkm
              simp only [↓reduceIte, iff_true]
              exact (hnewBag_getD v hv_lt).mpr (.inl rfl)
            · simp only [hkm, ↓reduceIte, iff_false]
              intro hvk
              exact hv_notMem ((hmax k (by omega)).1 v hv_lt hvk)
          by_cases him : i = m
          · subst him
            have hvj : ((st.2.bags ++ [newBag]).getD j []).getD v false = true := by
              rw [← heq v hv_lt]; exact (hv_only_m m hi).mpr rfl
            exact ((hv_only_m j hj).mp hvj).symm
          · by_cases hjm : j = m
            · subst hjm
              have hvi : ((st.2.bags ++ [newBag]).getD i []).getD v false = true := by
                rw [heq v hv_lt]; exact (hv_only_m m hj).mpr rfl
              exact (hv_only_m i hi).mp hvi
            · refine hinj i (by omega) j (by omega) fun x hx ↦ ?_
              have h := heq x hx
              rw [hget_append_bag i hi, hget_append_bag j hj] at h
              simpa [him, hjm] using h
        · intro C hC hC_cl
          by_cases hvC : ⟨v, hv_lt⟩ ∈ C
          · refine ⟨m, by simp [m], fun u hu ↦ ?_⟩
            rw [hget_append_bag m (by omega)]
            simp only [↓reduceIte]
            by_cases huv : u = ⟨v, hv_lt⟩
            · subst huv; exact (hnewBag_getD v hv_lt).mpr (.inl rfl)
            · have huc : u.1 ∈ consumed := by
                rcases List.mem_append.mp (hC u hu) with h | h
                · exact h
                · exact (huv (Fin.ext (List.mem_singleton.mp h))).elim
              exact (hnewBag_getD u.1 u.2).mpr
                (.inr ⟨huc, (graphOfAdj_adj_iff hvalid).mp (hC_cl hvC hu (Ne.symm huv))⟩)
          · have hC_old : ∀ u ∈ C, u.1 ∈ consumed := fun u hu ↦ by
              rcases List.mem_append.mp (hC u hu) with h | h
              · exact h
              · have hu_eq : u = ⟨v, hv_lt⟩ := Fin.ext (List.mem_singleton.mp h)
                exact (hvC (hu_eq ▸ hu)).elim
            obtain ⟨q, hq_lt, hq_cov⟩ := hcov C hC_old hC_cl
            refine ⟨q, by rw [List.length_append, List.length_singleton]; omega, fun u hu ↦ ?_⟩
            rw [hget_append_bag q (by omega)]
            have hqm : q ≠ m := by omega
            simp only [hqm, ↓reduceIte]
            exact hq_cov u hu
        · intro x hx i hi hxi ⟨j, hji, hxj⟩
          simp only [List.length_append, List.length_singleton] at hi
          rw [hget_append_bag i hi] at hxi
          by_cases him : i = m
          · subst him
            simp only [↓reduceIte] at hxi
            have hxv : x ≠ v := by
              rintro rfl
              rw [hget_append_bag j (by omega)] at hxj
              have hjm : j ≠ m := by omega
              simp only [hjm, ↓reduceIte] at hxj
              exact hv_notMem ((hmax j (by omega)).1 x hv_lt hxj)
            have hx_nb : nb.getD x false = true :=
              (hnb_getD x hx).mpr (((hnewBag_getD x hx).mp hxi).resolve_left hxv)
            refine ⟨p, hp_lt, ?_, ?_⟩
            · rw [hget_append_par m (by omega)]; simp
            · rw [hget_append_bag p (by omega)]
              have hpm : p ≠ m := by omega
              simp only [hpm, ↓reduceIte]
              exact hp_sub_iff x hx hx_nb
          · simp only [him, ↓reduceIte] at hxi
            rw [hget_append_bag j (by omega)] at hxj
            have hjm : j ≠ m := by omega
            simp only [hjm, ↓reduceIte] at hxj
            obtain ⟨q, hq_lt, hq_par, hq_mem⟩ :=
              hrun x hx i (by omega) hxi ⟨j, hji, hxj⟩
            refine ⟨q, hq_lt, ?_, ?_⟩
            · rw [hget_append_par i hi]
              simp only [him, ↓reduceIte]
              exact hq_par
            · rw [hget_append_bag q (by omega)]
              have hqm : q ≠ m := by omega
              simp only [hqm, ↓reduceIte]
              exact hq_mem

/-- **Clique-tree builder correctness**: for a nonempty valid chordal adjacency matrix `adj` with
`hrpeo : IsRevPEO adj rpeo`, `ct := buildCliqueTree adj rpeo` produces an exact
`SimpleGraph.IsJunctionTree` on `Fin ct.parents.length` with valid root-`0` parent pointers and
at most `adj.length` bags. -/
theorem buildCliqueTree_spec {adj : List (List Bool)} (hvalid : IsValidAdjMatrix adj)
    (hne : 0 < adj.length) {rpeo : List ℕ} (hrpeo : IsRevPEO adj rpeo) :
    let ct := buildCliqueTree adj rpeo
    ct.bags.length = ct.parents.length ∧
    ct.bags.length ≤ adj.length ∧
    (∀ b ∈ ct.bags, b.length = adj.length) ∧
    IsValidParentList ct.parents ∧
    (graphOfAdj adj).IsJunctionTree (treeOfParents ct.parents)
      (fun i : Fin ct.parents.length ↦
        {v : Fin adj.length | (ct.bags.getD i.1 []).getD v.1 false = true}) := by
  intro ct
  have hfold : ∀ k ≤ rpeo.length,
      CliqueTreeInv adj (rpeo.take k)
        ((rpeo.take k).foldl (cliqueTreeStep adj) (List.replicate adj.length false, ⟨[], []⟩)) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨by simp, fun x hx ↦ by simp [List.getD_eq_getElem?_getD, hx], rfl, le_rfl,
        by simp, fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ (h rfl).elim⟩
    | succ k ih =>
      rw [List.take_succ_eq_append_getElem (by omega), List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      exact cliqueTreeInv_step hvalid hrpeo
        (by simpa [List.take_succ_eq_append_getElem (by omega)] using List.take_prefix (k + 1) rpeo)
        (ih (by omega))
  have hfin := hfold rpeo.length le_rfl
  rw [List.take_length] at hfin
  rcases hfin with ⟨_, _, hbp_len, hbm_le, hbag_len, _, hne_inv⟩
  have hct_eq :
      ct = (rpeo.foldl (cliqueTreeStep adj) (List.replicate adj.length false, ⟨[], []⟩)).2 := rfl
  rw [← hct_eq] at hbp_len hbm_le hbag_len hne_inv
  have hr_ne : rpeo ≠ [] := by
    intro h; have := hrpeo.length_eq; rw [h] at this; simp at this; omega
  obtain ⟨hpar, hmax, hinj, hcov, hrun⟩ := hne_inv hr_ne
  have hmem_all : ∀ x < adj.length, x ∈ rpeo := by
    intro x hx
    by_contra hnot
    let S : Finset ℕ := (Finset.univ : Finset (Fin adj.length)).image Fin.val
    have hxS : x ∈ S := Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩
    have hsub : rpeo.toFinset ⊆ S.erase x := by
      intro y hy
      have hy_r := List.mem_toFinset.mp hy
      exact Finset.mem_erase.mpr ⟨fun h ↦ hnot (h ▸ hy_r),
        Finset.mem_image.mpr ⟨⟨y, hrpeo.lt_len y hy_r⟩, Finset.mem_univ _, rfl⟩⟩
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hrpeo.nodup, hrpeo.length_eq,
      Finset.card_erase_of_mem hxS] at hcard
    have hScard : S.card = adj.length := by
      simp [S, Finset.card_image_of_injective _ Fin.val_injective]
    omega
  let bag : Fin ct.parents.length → Set (Fin adj.length) :=
    fun i ↦ {v | (ct.bags.getD i.1 []).getD v.1 false = true}
  have hct_len : ct.bags.length ≤ adj.length := hrpeo.length_eq ▸ hbm_le
  refine ⟨hbp_len, hct_len, hbag_len, hpar, ?_⟩
  rw [SimpleGraph.isJunctionTree_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [SimpleGraph.isTreeDecomposition_iff]
    refine ⟨treeOfParents_isTree hpar, ?_, ?_, ?_⟩
    · ext v
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨i, hi, hic⟩ := hcov {v}
        (fun u hu ↦ by rw [Finset.mem_singleton.mp hu]; exact hmem_all v.1 v.2) (by simp)
      have hi' : i < ct.parents.length := by omega
      exact ⟨⟨i, hi'⟩, hic v (Finset.mem_singleton_self v)⟩
    · intro u v huv
      obtain ⟨i, hi, hic⟩ := hcov {u, v} (fun x hx ↦ hmem_all x.1 x.2)
        (by
          intro a ha b hb hab
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact (hab rfl).elim
          · exact huv
          · exact huv.symm
          · exact (hab rfl).elim)
      have hi' : i < ct.parents.length := by omega
      exact ⟨⟨i, hi'⟩, hic u (by simp), hic v (by simp)⟩
    · intro v ⟨i, hi⟩ ⟨j, hj⟩
      have hreach_min : ∀ a : {t : Fin ct.parents.length // v ∈ bag t},
          ∃ r : {t : Fin ct.parents.length // v ∈ bag t},
            (∀ b : {t : Fin ct.parents.length // v ∈ bag t}, r.1.1 ≤ b.1.1) ∧
            ((treeOfParents ct.parents).induce {t | v ∈ bag t}).Reachable a r := by
        intro a
        induction ha : a.1.1 using Nat.strong_induction_on generalizing a with
        | _ k ih =>
          by_cases hmin : ∀ b : {t : Fin ct.parents.length // v ∈ bag t}, a.1.1 ≤ b.1.1
          · exact ⟨a, hmin, SimpleGraph.Reachable.refl a⟩
          · push Not at hmin
            obtain ⟨b, hb⟩ := hmin
            have ha_lt : a.1.1 < ct.bags.length := by omega
            obtain ⟨p, hp_lt, hp_par, hp_mem⟩ := hrun v.1 v.2 a.1.1 ha_lt a.2 ⟨b.1.1, hb, b.2⟩
            let pa : {t : Fin ct.parents.length // v ∈ bag t} :=
              ⟨⟨p, lt_trans hp_lt a.1.2⟩, hp_mem⟩
            have hadj : ((treeOfParents ct.parents).induce {t | v ∈ bag t}).Adj a pa :=
              ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [pa] at this; omega, .inl hp_par⟩
            obtain ⟨r, hr_min, hr_reach⟩ := ih p (by omega) pa rfl
            exact ⟨r, hr_min, hadj.reachable.trans hr_reach⟩
      obtain ⟨r₁, hr₁_min, hr₁⟩ := hreach_min ⟨i, hi⟩
      obtain ⟨r₂, hr₂_min, hr₂⟩ := hreach_min ⟨j, hj⟩
      have hr_eq : r₁ = r₂ := Subtype.ext (Fin.ext (le_antisymm (hr₁_min r₂) (hr₂_min r₁)))
      exact hr₁.trans (hr_eq ▸ hr₂.symm)
  · intro i j hij
    have hi_lt : i.1 < ct.bags.length := by omega
    have hj_lt : j.1 < ct.bags.length := by omega
    refine Fin.ext (hinj i.1 hi_lt j.1 hj_lt fun x hx ↦ ?_)
    have hbag_eq : bag i = bag j := hij
    have hiff : (⟨x, hx⟩ : Fin adj.length) ∈ bag i ↔ (⟨x, hx⟩ : Fin adj.length) ∈ bag j := by
      rw [hbag_eq]
    dsimp [bag] at hiff
    cases h1 : (ct.bags.getD i.1 []).getD x false <;>
      cases h2 : (ct.bags.getD j.1 []).getD x false
    · rfl
    · exfalso; have := hiff.mpr h2; rw [h1] at this; cases this
    · exfalso; have := hiff.mp h1; rw [h2] at this; cases this
    · rfl
  · intro i
    have hi_lt : i.1 < ct.bags.length := by omega
    rw [SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj]
    obtain ⟨_, hcl, hmx⟩ := hmax i.1 hi_lt
    refine ⟨fun u hu v hv huv ↦ hcl u v hu hv huv, fun y hy ↦ ?_⟩
    have hyF : (ct.bags.getD i.1 []).getD y.1 false = false := Bool.eq_false_iff.mpr hy
    exact hmx y (hmem_all y.1 y.2) hyF
  · intro C hC
    classical
    let Cf : Finset (Fin adj.length) := (Set.toFinite C).toFinset
    have hCf_cl : (graphOfAdj adj).IsClique (Cf : Set (Fin adj.length)) := by
      simpa [Cf] using hC.prop
    obtain ⟨i, hi, hic⟩ := hcov Cf (fun u _ ↦ hmem_all u.1 u.2) hCf_cl
    have hi' : i < ct.parents.length := by omega
    refine ⟨⟨i, hi'⟩, ?_⟩
    have hsub : C ⊆ bag ⟨i, hi'⟩ := fun u hu ↦
      hic u ((Set.Finite.mem_toFinset _).mpr hu)
    have hcl_i : (graphOfAdj adj).IsClique (bag ⟨i, hi'⟩) :=
      fun u hu v hv huv ↦ (hmax i hi).2.1 u v hu hv huv
    exact (hC.eq_of_subset hcl_i hsub).symm

theorem computableInPolyTime_bitsSubset :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool ↦ bitsSubset p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) encBits) encBool := by
  unfold bitsSubset
  let EIn := encPair (encPair encUnary encBits) encBits
  have hn : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool ↦ p.1.1) EIn encUnary := by
    polytime
  have hrange : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool ↦ List.range p.1.1)
      EIn (encList encUnary) :=
    ComputableInPolyTime.unary_range' hn
  have ha_p : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List Bool) × ℕ ↦ q.1.1.2)
      (encPair EIn encUnary) encBits := by polytime
  have hb_p : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List Bool) × ℕ ↦ q.1.2)
      (encPair EIn encUnary) encBits := by polytime
  have hi_p : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List Bool) × ℕ ↦ q.2)
      (encPair EIn encUnary) encUnary := by polytime
  have hbody : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List Bool) × ℕ ↦
      !q.1.1.2.getD q.2 false || q.1.2.getD q.2 false)
      (encPair EIn encUnary) encBool := by
    have ha := ComputableInPolyTime.bitsGetDWithInput ha_p hi_p false
    have hb := ComputableInPolyTime.bitsGetDWithInput hb_p hi_p false
    exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_not.comp ha) hb
  exact ComputableInPolyTime.allWithInput
    (test := fun (p : (ℕ × List Bool) × List Bool) (i : ℕ) ↦
      !p.1.2.getD i false || p.2.getD i false)
    hrange hbody

theorem computableInPolyTime_cliqueTreeStep :
    ComputableInPolyTime
      (fun p : (List (List Bool) × (List Bool × CliqueTreeData)) × ℕ ↦
        cliqueTreeStep p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encBits) (encPair encBits encCliqueTreeData)) encUnary)
      (encPair encBits encCliqueTreeData) := by
  unfold cliqueTreeStep
  let EIn := encPair (encPair (encList encBits) (encPair encBits encCliqueTreeData)) encUnary
  let EOut := encPair encBits encCliqueTreeData
  have hadj : ComputableInPolyTime (fun p : (List (List Bool) × (List Bool × CliqueTreeData)) × ℕ ↦
      p.1.1) EIn (encList encBits) := by polytime
  have hins : ComputableInPolyTime (fun p : (List (List Bool) × (List Bool × CliqueTreeData)) × ℕ ↦
      p.1.2.1) EIn encBits := by polytime
  have hct : ComputableInPolyTime (fun p : (List (List Bool) × (List Bool × CliqueTreeData)) × ℕ ↦
      p.1.2.2) EIn encCliqueTreeData := by polytime
  have hv : ComputableInPolyTime (fun p : (List (List Bool) × (List Bool × CliqueTreeData)) × ℕ ↦
      p.2) EIn encUnary := by polytime
  have hn : ComputableInPolyTime (fun p : (List (List Bool) × (List Bool × CliqueTreeData)) × ℕ ↦
      p.1.1.length) EIn encUnary := (ComputableInPolyTime.length_list encBits).comp hadj
  have hbags : ComputableInPolyTime (fun p : (List (List Bool) × (List Bool × CliqueTreeData)) × ℕ ↦
      p.1.2.2.bags) EIn (encList encBits) := encCliqueTreeData_bags_polyTime hct
  have hpars : ComputableInPolyTime (fun p : (List (List Bool) × (List Bool × CliqueTreeData)) × ℕ ↦
      p.1.2.2.parents) EIn (encList (encOption encUnary)) := encCliqueTreeData_parents_polyTime hct
  have hins' : ComputableInPolyTime (fun p : (List (List Bool) × (List Bool × CliqueTreeData)) × ℕ ↦
      bitsSet p.1.2.1 p.2 true) EIn encBits :=
    computableInPolyTime_bitsSet.comp ((hins.prod hv).prod (ComputableInPolyTime.const true))
  have hcond_empty : ComputableInPolyTime
      (fun p : (List (List Bool) × (List Bool × CliqueTreeData)) × ℕ ↦
        decide (p.1.2.2.bags.isEmpty = true)) EIn encBool := by
    have h := (ComputableInPolyTime.listIsEmpty' encBits).comp hbags
    convert h using 1
    funext p
    simp only [Function.comp_apply, Bool.decide_eq_true]
  have hrep_false : ComputableInPolyTime
      (fun p : (List (List Bool) × (List Bool × CliqueTreeData)) × ℕ ↦
        List.replicate p.1.1.length false) EIn encBits :=
    (bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.replicate hn (ComputableInPolyTime.const false))
  have hbag0 : ComputableInPolyTime
      (fun p : (List (List Bool) × (List Bool × CliqueTreeData)) × ℕ ↦
        bitsSet (List.replicate p.1.1.length false) p.2 true) EIn encBits :=
    computableInPolyTime_bitsSet.comp ((hrep_false.prod hv).prod (ComputableInPolyTime.const true))
  have hbr1 : ComputableInPolyTime
      (fun p : (List (List Bool) × (List Bool × CliqueTreeData)) × ℕ ↦
        (bitsSet p.1.2.1 p.2 true,
          (⟨[bitsSet (List.replicate p.1.1.length false) p.2 true], [none]⟩ : CliqueTreeData)))
      EIn EOut :=
    hins'.prod (encCliqueTreeData_mk_polyTime
      (ComputableInPolyTime.cons' hbag0 (ComputableInPolyTime.const []))
      (ComputableInPolyTime.const [none]))
  have hnb_list : ComputableInPolyTime
      (fun p : (List (List Bool) × (List Bool × CliqueTreeData)) × ℕ ↦
        (List.range p.1.1.length).map fun x ↦ p.1.2.1.getD x false && adjEntry p.1.1 p.2 x)
      EIn (encList encBool) := by
    have hrange := ComputableInPolyTime.unary_range' hn
    have hins_q : ComputableInPolyTime
        (fun q : ((List (List Bool) × (List Bool × CliqueTreeData)) × ℕ) × ℕ ↦ q.1.1.2.1)
        (encPair EIn encUnary) encBits := hins.comp (ComputableInPolyTime.fst EIn encUnary)
    have hadj_q : ComputableInPolyTime
        (fun q : ((List (List Bool) × (List Bool × CliqueTreeData)) × ℕ) × ℕ ↦ q.1.1.1)
        (encPair EIn encUnary) (encList encBits) :=
      hadj.comp (ComputableInPolyTime.fst EIn encUnary)
    have hv_q : ComputableInPolyTime
        (fun q : ((List (List Bool) × (List Bool × CliqueTreeData)) × ℕ) × ℕ ↦ q.1.2)
        (encPair EIn encUnary) encUnary := hv.comp (ComputableInPolyTime.fst EIn encUnary)
    have hx_q : ComputableInPolyTime
        (fun q : ((List (List Bool) × (List Bool × CliqueTreeData)) × ℕ) × ℕ ↦ q.2)
        (encPair EIn encUnary) encUnary := ComputableInPolyTime.snd EIn encUnary
    have hf : ComputableInPolyTime
        (fun q : ((List (List Bool) × (List Bool × CliqueTreeData)) × ℕ) × ℕ ↦
          q.1.1.2.1.getD q.2 false && adjEntry q.1.1.1 q.1.2 q.2)
        (encPair EIn encUnary) encBool :=
      ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bitsGetDWithInput hins_q hx_q false)
        (computableInPolyTime_adjEntry.comp ((hadj_q.prod hv_q).prod hx_q))
    exact ComputableInPolyTime.mapWith hf ComputableInPolyTime.id' hrange
  have hnb : ComputableInPolyTime
      (fun p : (List (List Bool) × (List Bool × CliqueTreeData)) × ℕ ↦
        (List.range p.1.1.length).map fun x ↦ p.1.2.1.getD x false && adjEntry p.1.1 p.2 x)
      EIn encBits := (bits_encList_polyTime encBool).2.comp hnb_list
  have hnewBag : ComputableInPolyTime
      (fun p : (List (List Bool) × (List Bool × CliqueTreeData)) × ℕ ↦
        bitsSet ((List.range p.1.1.length).map fun x ↦ p.1.2.1.getD x false && adjEntry p.1.1 p.2 x)
          p.2 true) EIn encBits :=
    computableInPolyTime_bitsSet.comp ((hnb.prod hv).prod (ComputableInPolyTime.const true))
  have hm : ComputableInPolyTime (fun p : (List (List Bool) × (List Bool × CliqueTreeData)) × ℕ ↦
      p.1.2.2.bags.length) EIn encUnary := (ComputableInPolyTime.length_list encBits).comp hbags
  have hfind_p : ComputableInPolyTime
      (fun p : (List (List Bool) × (List Bool × CliqueTreeData)) × ℕ ↦
        ((List.range p.1.2.2.bags.length).find? fun i ↦
          bitsSubset p.1.1.length
            ((List.range p.1.1.length).map fun x ↦ p.1.2.1.getD x false && adjEntry p.1.1 p.2 x)
            (p.1.2.2.bags.getD i []))) EIn (encOption encUnary) := by
    have hrange_m := ComputableInPolyTime.unary_range' hm
    have htest_p : ComputableInPolyTime
        (fun q : ((List (List Bool) × (List Bool × CliqueTreeData)) × ℕ) × ℕ ↦
          bitsSubset q.1.1.1.length
            ((List.range q.1.1.1.length).map fun x ↦
              q.1.1.2.1.getD x false && adjEntry q.1.1.1 q.1.2 x)
            (q.1.1.2.2.bags.getD q.2 [])) (encPair EIn encUnary) encBool := by
      have hnb' := hnb.comp (ComputableInPolyTime.fst EIn encUnary)
      have hn' := hn.comp (ComputableInPolyTime.fst EIn encUnary)
      have hbag_i := ComputableInPolyTime.listGetDWithInput
        (hbags.comp (ComputableInPolyTime.fst EIn encUnary))
        (ComputableInPolyTime.snd EIn encUnary) []
      exact computableInPolyTime_bitsSubset.comp ((hn'.prod hnb').prod hbag_i)
    exact ComputableInPolyTime.findWithInput
      (test := fun (p : (List (List Bool) × (List Bool × CliqueTreeData)) × ℕ) (i : ℕ) ↦
        bitsSubset p.1.1.length
          ((List.range p.1.1.length).map fun x ↦
            p.1.2.1.getD x false && adjEntry p.1.1 p.2 x)
          (p.1.2.2.bags.getD i []))
      hrange_m htest_p
  have hp_idx : ComputableInPolyTime
      (fun p : (List (List Bool) × (List Bool × CliqueTreeData)) × ℕ ↦
        ((List.range p.1.2.2.bags.length).find? fun i ↦
          bitsSubset p.1.1.length
            ((List.range p.1.1.length).map fun x ↦ p.1.2.1.getD x false && adjEntry p.1.1 p.2 x)
            (p.1.2.2.bags.getD i [])).getD 0) EIn encUnary :=
    ComputableInPolyTime.optionGetDWithInput hfind_p (ComputableInPolyTime.const 0)
  have hbag_p := ComputableInPolyTime.listGetDWithInput hbags hp_idx []
  have hcond_sub : ComputableInPolyTime
      (fun p : (List (List Bool) × (List Bool × CliqueTreeData)) × ℕ ↦
        decide (bitsSubset p.1.1.length
          (p.1.2.2.bags.getD
            (((List.range p.1.2.2.bags.length).find? fun i ↦
              bitsSubset p.1.1.length
                ((List.range p.1.1.length).map fun x ↦
                  p.1.2.1.getD x false && adjEntry p.1.1 p.2 x)
                (p.1.2.2.bags.getD i [])).getD 0) [])
          ((List.range p.1.1.length).map fun x ↦
            p.1.2.1.getD x false && adjEntry p.1.1 p.2 x) = true)) EIn encBool := by
    have h := computableInPolyTime_bitsSubset.comp ((hn.prod hbag_p).prod hnb)
    convert h using 1
    funext p
    simp only [Function.comp_apply, Bool.decide_eq_true]
  have hbr2a : ComputableInPolyTime
      (fun p : (List (List Bool) × (List Bool × CliqueTreeData)) × ℕ ↦
        (bitsSet p.1.2.1 p.2 true,
          (⟨listSet p.1.2.2.bags
              (((List.range p.1.2.2.bags.length).find? fun i ↦
                bitsSubset p.1.1.length
                  ((List.range p.1.1.length).map fun x ↦
                    p.1.2.1.getD x false && adjEntry p.1.1 p.2 x)
                  (p.1.2.2.bags.getD i [])).getD 0)
              (bitsSet ((List.range p.1.1.length).map fun x ↦
                p.1.2.1.getD x false && adjEntry p.1.1 p.2 x) p.2 true),
            p.1.2.2.parents⟩ : CliqueTreeData))) EIn EOut :=
    hins'.prod (encCliqueTreeData_mk_polyTime
      ((computableInPolyTime_listSet encBits).comp ((hbags.prod hp_idx).prod hnewBag)) hpars)
  have hbr2b : ComputableInPolyTime
      (fun p : (List (List Bool) × (List Bool × CliqueTreeData)) × ℕ ↦
        (bitsSet p.1.2.1 p.2 true,
          (⟨p.1.2.2.bags ++ [bitsSet ((List.range p.1.1.length).map fun x ↦
              p.1.2.1.getD x false && adjEntry p.1.1 p.2 x) p.2 true],
            p.1.2.2.parents ++ [some (((List.range p.1.2.2.bags.length).find? fun i ↦
              bitsSubset p.1.1.length
                ((List.range p.1.1.length).map fun x ↦
                  p.1.2.1.getD x false && adjEntry p.1.1 p.2 x)
                (p.1.2.2.bags.getD i [])).getD 0)]⟩ : CliqueTreeData))) EIn EOut :=
    hins'.prod (encCliqueTreeData_mk_polyTime
      (ComputableInPolyTime.listAppend' hbags
        (ComputableInPolyTime.cons' hnewBag (ComputableInPolyTime.const [])))
      (ComputableInPolyTime.listAppend' hpars
        (ComputableInPolyTime.cons' ((ComputableInPolyTime.optionSome encUnary).comp hp_idx)
          (ComputableInPolyTime.const []))))
  exact ComputableInPolyTime.ite_decide hcond_empty hbr1
    (ComputableInPolyTime.ite_decide hcond_sub hbr2a hbr2b)

theorem computableInPolyTime_buildCliqueTree :
    ComputableInPolyTime (fun p : List (List Bool) × List ℕ ↦ buildCliqueTree p.1 p.2)
      (encPair (encList encBits) (encList encUnary)) encCliqueTreeData := by
  unfold buildCliqueTree
  let EIn := encPair (encList encBits) (encList encUnary)
  let ESt := encPair encBits encCliqueTreeData
  have hpar : ComputableInPolyTime (fun p : List (List Bool) × List ℕ ↦ p.1)
      EIn (encList encBits) := by polytime
  have hlist : ComputableInPolyTime (fun p : List (List Bool) × List ℕ ↦ p.2)
      EIn (encList encUnary) := by polytime
  have hinit : ComputableInPolyTime
      (fun p : List (List Bool) × List ℕ ↦
        (List.replicate p.1.length false, (⟨[], []⟩ : CliqueTreeData))) EIn ESt :=
    ((bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.replicate
        ((ComputableInPolyTime.length_list encBits).comp hpar)
        (ComputableInPolyTime.const false))).prod
      (ComputableInPolyTime.const (⟨[], []⟩ : CliqueTreeData))
  let inv (x : List (List Bool) × List ℕ) (consumed : List ℕ)
      (st : List Bool × CliqueTreeData) : Prop :=
    st.1.length = x.1.length ∧
    st.2.bags.length ≤ consumed.length ∧
    st.2.parents.length ≤ consumed.length ∧
    (∀ b ∈ st.2.bags, b.length = x.1.length) ∧
    (∀ o ∈ st.2.parents, ∀ q, o = some q → q ≤ consumed.length)
  let sz (x : List (List Bool) × List ℕ) : ℕ :=
    2 * x.1.length + 1 +
      2 * (x.2.length * (2 * x.1.length + 1)) + 1 +
      x.2.length * (2 * (x.2.length + 1) + 1)
  have hsz_poly : PolyBounded (fun x ↦ (EIn x).length) sz := by
    have hL1 : PolyBounded (fun x : List (List Bool) × List ℕ ↦ (EIn x).length)
        (fun x ↦ x.1.length) :=
      ((ComputableInPolyTime.length_list encBits).comp hpar).polyBounded
    have hL2 : PolyBounded (fun x : List (List Bool) × List ℕ ↦ (EIn x).length)
        (fun x ↦ x.2.length) :=
      ((ComputableInPolyTime.length_list encUnary).comp hlist).polyBounded
    exact (((((PolyBounded.const 2).mul hL1).add (.const 1)).add
        ((PolyBounded.const 2).mul (hL2.mul (((PolyBounded.const 2).mul hL1).add (.const 1))))).add
        (.const 1)).add
      (hL2.mul (((PolyBounded.const 2).mul (hL2.add (.const 1))).add (.const 1)))
  have hfold := (ComputableInPolyTime.foldlWith_spec (encB := ESt) (step := cliqueTreeStep)
    hpar hlist hinit computableInPolyTime_cliqueTreeStep inv
    (fun x ↦ ⟨by simp, by simp, by simp, by simp, by simp⟩)
    (fun x consumed st v _ ⟨h1, h2, h3, h4, h5⟩ ↦ by
      unfold cliqueTreeStep
      dsimp only
      split_ifs with he hsub
      · refine ⟨by simp [bitsSet_length, h1], by simp, by simp, ?_, ?_⟩
        · intro b hb; rw [List.mem_singleton.mp hb]; simp [bitsSet_length]
        · intro o ho q hq; rw [List.mem_singleton.mp ho] at hq; cases hq
      · refine ⟨by simp [bitsSet_length, h1], by simp [listSet_length]; omega,
          by simp; omega, ?_, ?_⟩
        · intro b hb
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
          have hget_gen : ∀ (l : List (List Bool)) (k : ℕ) (hk : k < l.length),
              l.getD k [] = l[k] := fun l k hk ↦ by simp [List.getD_eq_getElem?_getD, hk]
          rw [← hget_gen _ i hi, listSet_getD]
          split_ifs with h
          · simp [bitsSet_length]
          · have hi' : i < st.2.bags.length := by simpa [listSet_length] using hi
            exact h4 _ (by simp [List.getD_eq_getElem?_getD, hi'])
        · intro o ho q hq
          have := h5 o ho q hq; simp; omega
      · refine ⟨by simp [bitsSet_length, h1], by simp; omega, by simp; omega, ?_, ?_⟩
        · intro b hb
          rcases List.mem_append.mp hb with hb1 | hb2
          · exact h4 b hb1
          · rw [List.mem_singleton.mp hb2]; simp [bitsSet_length]
        · intro o ho q hq
          rcases List.mem_append.mp ho with ho1 | ho2
          · have := h5 o ho1 q hq; simp; omega
          · rw [List.mem_singleton.mp ho2] at hq
            have hq_eq : q = ((List.range st.2.bags.length).find? fun i ↦
                bitsSubset x.1.length
                  ((List.range x.1.length).map fun y ↦ st.1.getD y false && adjEntry x.1 v y)
                  (st.2.bags.getD i [])).getD 0 :=
              (Option.some.inj hq).symm
            rw [hq_eq]
            cases hf : (List.range st.2.bags.length).find? fun i ↦
                bitsSubset x.1.length
                  ((List.range x.1.length).map fun y ↦ st.1.getD y false && adjEntry x.1 v y)
                  (st.2.bags.getD i []) with
            | none => simp
            | some r =>
              have hr : r < st.2.bags.length := List.mem_range.mp (List.mem_of_find?_eq_some hf)
              simp; omega)
    hsz_poly
    (fun x consumed st hpref ⟨h1, h2, h3, h4, h5⟩ ↦ by
      have hclen : consumed.length ≤ x.2.length := hpref.length_le
      have hbags_len : (encList encBits st.2.bags).length ≤
          x.2.length * (2 * x.1.length + 1) := by
        rw [length_encList]
        have hsum := List.sum_le_length_nsmul (st.2.bags.map fun b ↦ 2 * (encBits b).length + 1)
          (2 * x.1.length + 1) (by
            intro y hy
            obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
            have := h4 b hb; enc_len)
        have hlen_le : st.2.bags.length ≤ x.2.length := h2.trans hclen
        calc (st.2.bags.map fun b ↦ 2 * (encBits b).length + 1).sum
            ≤ st.2.bags.length * (2 * x.1.length + 1) := by simpa [Nat.mul_comm] using hsum
          _ ≤ x.2.length * (2 * x.1.length + 1) := Nat.mul_le_mul_right _ hlen_le
      have hpars_len : (encList (encOption encUnary) st.2.parents).length ≤
          x.2.length * (2 * (x.2.length + 1) + 1) := by
        rw [length_encList]
        have hsum := List.sum_le_length_nsmul
          (st.2.parents.map fun o ↦ 2 * (encOption encUnary o).length + 1)
          (2 * (x.2.length + 1) + 1) (by
            intro y hy
            obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hy
            cases o with
            | none => enc_len
            | some q =>
              have hq : q ≤ x.2.length := (h5 (some q) ho q rfl).trans hclen
              enc_len)
        have hlen_le : st.2.parents.length ≤ x.2.length := h3.trans hclen
        calc (st.2.parents.map fun o ↦ 2 * (encOption encUnary o).length + 1).sum
            ≤ st.2.parents.length * (2 * (x.2.length + 1) + 1) := by simpa [Nat.mul_comm] using hsum
          _ ≤ x.2.length * (2 * (x.2.length + 1) + 1) := Nat.mul_le_mul_right _ hlen_le
      change (encPair encBits encCliqueTreeData st).length ≤ sz x
      dsimp only [sz]
      enc_len [encCliqueTreeData_apply])).1
  exact (ComputableInPolyTime.snd encBits encCliqueTreeData).comp hfold

end RootedCliqueTreeBuilder

end Papers.arxiv_2604_20457
