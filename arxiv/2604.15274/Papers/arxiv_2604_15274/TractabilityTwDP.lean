module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Lauerbach, Konstanty
   Junosza-Szaniawski, Marie Diana Sieper, Alexander Wolff, "The Parameterized Complexity of
   Coloring Mixed Graphs", arXiv:2604.15274, https://arxiv.org/abs/2604.15274. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15274.TractabilityTwDPJoinTime
public import Papers.arxiv_2604_15274.TractabilityTwDPTree

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Theorem 15: Exact `O^*(k^{\mathrm{tw}})` Treewidth Dynamic Program (`arXiv:2604.15274`)

This module proves the `O((x.k ^ x.bagWidth + 1) · (|enc x| + 1) ^ c)` time and space complexity
bound for `twDPAlg`, establishing **Theorem 15** (`\label{thm:tw-algo-coloring}`,
`paper.tex:762–766`) together with an unconditional non-degenerate witness under standard Lean
axioms.

## Main results

* `Papers.«arxiv-2604.15274».thm_tw_algo_coloring`: **Theorem 15** (`\label{thm:tw-algo-coloring}`,
  `paper.tex:762–766`) — given a mixed graph and a tree decomposition of width `tw`,
  `k`-`MixedColoring` is decided in `O((x.k ^ x.bagWidth + 1) · (|enc x| + 1) ^ c)` time and space.
* `Papers.«arxiv-2604.15274».thm_tw_algo_coloring_nonvacuity`: unconditional non-degenerate witness
  with a nontrivial mixed graph (`tw = 1`) and valid tree decomposition.
-/

public section

namespace Papers.arxiv_2604_15274

open Cslib.Complexity PaperLib Turing.MultiTapeTM

/-! ### 3. Polynomial-Time Tree Helpers and `ComputableInO` Bound for Theorem 15 -/

private theorem dedup_eq_foldl (l : List ℕ) :
    l.dedup = l.reverse.foldl (fun acc v ↦ if decide (v ∈ acc) then acc else v :: acc) [] := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
    by_cases h : a ∈ xs
    · simp [List.dedup_cons_of_mem h, h]
    · simp [List.dedup_cons_of_notMem h, h]

private theorem computableInPolyTime_dedupNat :
    ComputableInPolyTime (fun l : List ℕ ↦ l.dedup) (encList encNat) (encList encNat) := by
  have hrev : ComputableInPolyTime (fun l : List ℕ ↦ l.reverse) (encList encNat) (encList encNat) :=
    ComputableInPolyTime.listReverse encNat
  have hstep : ComputableInPolyTime
      (fun p : List ℕ × ℕ ↦ if decide (p.2 ∈ p.1) then p.1 else p.2 :: p.1)
      (encPair (encList encNat) encNat) (encList encNat) := by
    have hmem : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ decide (p.2 ∈ p.1))
        (encPair (encList encNat) encNat) encBool := by fun_prop
    exact ComputableInPolyTime.ite' hmem (ComputableInPolyTime.fst _ _)
      ((ComputableInPolyTime.snd _ _).cons' (ComputableInPolyTime.fst _ _))
  have hfold_le : ∀ (l : List ℕ) (acc : List ℕ),
      (encList encNat (l.foldl (fun a v ↦ if decide (v ∈ a) then a else v :: a) acc)).length ≤
        (encList encNat acc).length + (encList encNat l).length := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons v xs ih =>
      intro acc
      simp only [List.foldl_cons, encList_cons, List.length_append]
      split_ifs
      · exact (ih acc).trans (by omega)
      · exact (ih (v :: acc)).trans (by simp only [encList_cons, List.length_append]; omega)
  have hrev_len : ∀ l : List ℕ, (encList encNat l.reverse).length = (encList encNat l).length := by
    intro l
    induction l with
    | nil => rfl
    | cons v xs ih =>
      simp only [List.reverse_cons, encList_append, encList_cons, encList_nil, List.append_nil,
        List.length_append, ih]
      omega
  have hfold := ComputableInPolyTime.foldl' hrev (ComputableInPolyTime.const []) hstep
    (B := fun l ↦ (encList encNat l).length)
    ⟨fun n ↦ n, by fun_prop, fun _ ↦ le_rfl⟩
    (fun l i _ ↦ by
      have h1 := hfold_le (l.reverse.take i) []
      have h2 := encList_take_le l.reverse i
      simp only [encList_nil, List.length_nil, zero_add] at h1
      exact h1.trans (h2.trans (hrev_len l).le))
  exact hfold.of_enc_eq fun l ↦ congrArg (encList encNat) (dedup_eq_foldl l)

private theorem computableInPolyTime_canonBag :
    ComputableInPolyTime (fun p : MixedTreeDecompInstance × ℕ ↦ p.1.canonBag p.2)
      (encPair encMixedTreeDecompInstance encUnary) (encList encNat) := by
  have hget : ComputableInPolyTime (fun p : MixedTreeDecompInstance × ℕ ↦ p.1.bags.getD p.2 [])
      (encPair encMixedTreeDecompInstance encUnary) (encList encNat) := by
    have hbags : ComputableInPolyTime (fun p : MixedTreeDecompInstance × ℕ ↦ p.1.bags)
        (encPair encMixedTreeDecompInstance encUnary) (encList (encList encNat)) := by fun_prop
    exact (ComputableInPolyTime.listGetD []).comp
      (hbags.prod (ComputableInPolyTime.snd _ _))
  have hfilt : ComputableInPolyTime
      (fun p : MixedTreeDecompInstance × ℕ ↦
        (p.1.bags.getD p.2 []).filter fun v ↦ decide (v ∈ p.1.graph.vertices))
      (encPair encMixedTreeDecompInstance encUnary) (encList encNat) :=
    ComputableInPolyTime.filterWithInput hget (by fun_prop)
  exact computableInPolyTime_dedupNat.comp hfilt

private theorem computableInPolyTime_treeAdjBool :
    ComputableInPolyTime (fun p : (MixedTreeDecompInstance × ℕ) × ℕ ↦ treeAdjBool p.1.1 p.1.2 p.2)
      (encPair (encPair encMixedTreeDecompInstance encUnary) encUnary) encBool := by
  let encIn := encPair (encPair encMixedTreeDecompInstance encUnary) encUnary
  have hx : ComputableInPolyTime
      (fun p : (MixedTreeDecompInstance × ℕ) × ℕ ↦ p.1.1) encIn encMixedTreeDecompInstance := by
    fun_prop
  have hi : ComputableInPolyTime
      (fun p : (MixedTreeDecompInstance × ℕ) × ℕ ↦ p.1.2) encIn encUnary := by fun_prop
  have hj : ComputableInPolyTime
      (fun p : (MixedTreeDecompInstance × ℕ) × ℕ ↦ p.2) encIn encUnary := by fun_prop
  have hiB := ComputableInPolyTime.unary_to_binary.comp hi
  have hjB := ComputableInPolyTime.unary_to_binary.comp hj
  have hne := ComputableInPolyTime.decide_ne hi hj
  have he := encMixedTreeDecompInstance_treeEdges_polyTime hx
  have h1 := ComputableInPolyTime.decide_mem he (hiB.prod hjB)
  have h2 := ComputableInPolyTime.decide_mem he (hjB.prod hiB)
  exact (ComputableInPolyTime.bool_and' hne (ComputableInPolyTime.bool_or' h1 h2)).of_enc_eq
    fun _ ↦ rfl

private theorem encList_unary_le_of_lt (l : List ℕ) (m : ℕ) (h : ∀ u ∈ l, u < m) :
    (encList encUnary l).length ≤ l.length * (2 * m + 2) := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    have ha : a < m := h a List.mem_cons_self
    have hxs := ih fun u hu ↦ h u (List.mem_cons_of_mem a hu)
    simp only [encList_cons, List.length_append, List.length_cons, length_frame,
      encUnary_apply, List.length_replicate]
    nlinarith

private theorem computableInPolyTime_treeBfsOrder :
    ComputableInPolyTime treeBfsOrder encMixedTreeDecompInstance (encList encUnary) := by
  have hstep : ComputableInPolyTime
      (fun p : (MixedTreeDecompInstance × List ℕ) × ℕ ↦ bfsRound p.1.1 p.1.2)
      (encPair (encPair encMixedTreeDecompInstance (encList encUnary)) encUnary)
      (encList encUnary) := by
    let encS := encPair (encPair encMixedTreeDecompInstance (encList encUnary)) encUnary
    have hvis : ComputableInPolyTime
        (fun p : (MixedTreeDecompInstance × List ℕ) × ℕ ↦ p.1.2) encS (encList encUnary) := by
      fun_prop
    have hrng : ComputableInPolyTime
        (fun p : (MixedTreeDecompInstance × List ℕ) × ℕ ↦ List.range p.1.1.bags.length) encS
        (encList encUnary) := by fun_prop
    have htest : ComputableInPolyTime
        (fun q : ((MixedTreeDecompInstance × List ℕ) × ℕ) × ℕ ↦
          !decide (q.2 ∈ q.1.1.2) && q.1.1.2.any (fun u ↦ treeAdjBool q.1.1.1 u q.2))
        (encPair encS encUnary) encBool := by
      have hnot : ComputableInPolyTime
          (fun q : ((MixedTreeDecompInstance × List ℕ) × ℕ) × ℕ ↦ !decide (q.2 ∈ q.1.1.2))
          (encPair encS encUnary) encBool :=
        ComputableInPolyTime.bool_not.comp (by fun_prop)
      have hany : ComputableInPolyTime
          (fun q : ((MixedTreeDecompInstance × List ℕ) × ℕ) × ℕ ↦
            q.1.1.2.any (fun u ↦ treeAdjBool q.1.1.1 u q.2))
          (encPair encS encUnary) encBool :=
        ComputableInPolyTime.anyWithInput (by fun_prop)
          (computableInPolyTime_treeAdjBool.comp
            (by fun_prop : ComputableInPolyTime
              (fun r : (((MixedTreeDecompInstance × List ℕ) × ℕ) × ℕ) × ℕ ↦
                ((r.1.1.1.1, r.2), r.1.2))
              (encPair (encPair encS encUnary) encUnary)
              (encPair (encPair encMixedTreeDecompInstance encUnary) encUnary)))
      exact ComputableInPolyTime.bool_and' hnot hany
    exact ComputableInPolyTime.listAppend' hvis (ComputableInPolyTime.filterWithInput hrng htest)
  have hfold := ComputableInPolyTime.foldlWith
    (par := id) (list := fun x : MixedTreeDecompInstance ↦ List.range x.bags.length)
    (init := fun _ ↦ ([0] : List ℕ))
    (step := fun x vis _ ↦ bfsRound x vis)
    (by fun_prop) (by fun_prop) (ComputableInPolyTime.const [0]) hstep
    (B := fun x ↦ (x.bags.length + 1) * (2 * (x.bags.length + 1) + 2))
    ⟨fun n ↦ (n + 1) * (2 * (n + 1) + 2), by fun_prop, fun x ↦ by
      have hm := x.length_bags_le_enc
      nlinarith⟩
    (fun x i _ ↦ by
      have htake_eq : (List.range x.bags.length).take i = List.range (min i x.bags.length) := by
        rw [List.take_range]
      rw [htake_eq]
      by_cases hm : 0 < x.bags.length
      · obtain ⟨hnd, hlt⟩ := bfsAt_nodup_lt hm (min i x.bags.length)
        have hlen : (bfsAt x (min i x.bags.length)).length ≤ x.bags.length := by
          have hsub : (bfsAt x (min i x.bags.length)).toFinset ⊆ Finset.range x.bags.length := by
            intro u hu; exact Finset.mem_range.mpr (hlt u (List.mem_toFinset.mp hu))
          have hc := Finset.card_le_card hsub
          rwa [List.toFinset_card_of_nodup hnd, Finset.card_range] at hc
        have h1 := encList_unary_le_of_lt (bfsAt x (min i x.bags.length)) (x.bags.length + 1)
          fun u hu ↦ Nat.lt_succ_of_lt (hlt u hu)
        exact h1.trans (Nat.mul_le_mul_right _ (hlen.trans (Nat.le_succ _)))
      · have hm0 : x.bags.length = 0 := by omega
        simp [hm0, encList_cons, encList_nil, encUnary_apply])
  have hempty : ComputableInPolyTime (fun x : MixedTreeDecompInstance ↦ x.bags.isEmpty)
      encMixedTreeDecompInstance encBool := by fun_prop
  exact (ComputableInPolyTime.ite' hempty (ComputableInPolyTime.const []) hfold).of_enc_eq
    fun _ ↦ rfl

private theorem computableInPolyTime_treePostOrder :
    ComputableInPolyTime treePostOrder encMixedTreeDecompInstance (encList encUnary) :=
  (ComputableInPolyTime.listReverse encUnary).comp computableInPolyTime_treeBfsOrder

private theorem computableInPolyTime_treeChildrenOf :
    ComputableInPolyTime (fun p : MixedTreeDecompInstance × ℕ ↦ treeChildrenOf p.1 p.2)
      (encPair encMixedTreeDecompInstance encUnary) (encList encUnary) := by
  let encIn := encPair encMixedTreeDecompInstance encUnary
  have hrng : ComputableInPolyTime
      (fun p : MixedTreeDecompInstance × ℕ ↦ List.range p.1.bags.length) encIn
      (encList encUnary) := by fun_prop
  have hord : ComputableInPolyTime
      (fun q : (MixedTreeDecompInstance × ℕ) × ℕ ↦ treeBfsOrder q.1.1)
      (encPair encIn encUnary) (encList encUnary) :=
    computableInPolyTime_treeBfsOrder.comp (by fun_prop)
  have hidT : ComputableInPolyTime
      (fun q : (MixedTreeDecompInstance × ℕ) × ℕ ↦ (treeBfsOrder q.1.1).idxOf q.1.2)
      (encPair encIn encUnary) encUnary :=
    (ComputableInPolyTime.idxOf encUnary).comp (hord.prod (by fun_prop))
  have hidC : ComputableInPolyTime
      (fun q : (MixedTreeDecompInstance × ℕ) × ℕ ↦ (treeBfsOrder q.1.1).idxOf q.2)
      (encPair encIn encUnary) encUnary :=
    (ComputableInPolyTime.idxOf encUnary).comp (hord.prod (by fun_prop))
  have htest : ComputableInPolyTime
      (fun q : (MixedTreeDecompInstance × ℕ) × ℕ ↦
        treeAdjBool q.1.1 q.1.2 q.2 &&
          decide ((treeBfsOrder q.1.1).idxOf q.1.2 < (treeBfsOrder q.1.1).idxOf q.2))
      (encPair encIn encUnary) encBool :=
    ComputableInPolyTime.bool_and'
      (computableInPolyTime_treeAdjBool.comp (by fun_prop))
      (ComputableInPolyTime.unary_lt' hidT hidC)
  exact ComputableInPolyTime.filterWithInput hrng htest

private theorem encList_bits_length_le (tables : List (List Bool)) (M : ℕ)
    (h : ∀ tab ∈ tables, tab.length ≤ M) :
    (encList encBits tables).length ≤ tables.length * (2 * M + 2) := by
  induction tables with
  | nil => simp
  | cons tab rest ih =>
    have h1 := h tab List.mem_cons_self
    have h2 := ih fun u hu ↦ h u (List.mem_cons_of_mem tab hu)
    simp only [encList_cons, List.length_append, List.length_cons, length_frame, encBits_apply]
    nlinarith

private theorem dpStep_table_entry_le (x : MixedTreeDecompInstance) (k : ℕ)
    (tables : List (List Bool)) (t : ℕ)
    (hM : ∀ tab ∈ tables, tab.length ≤ k ^ (x.bagWidth + 1) + 1) (ht : t < x.bags.length) :
    ∀ tab ∈ dpStep x k tables t, tab.length ≤ k ^ (x.bagWidth + 1) + 1 := by
  have hbase_le : (validBagTable x.graph k (x.canonBag t)).length ≤ k ^ (x.bagWidth + 1) + 1 :=
    (validBagTable_length_le x.graph k (x.canonBag t)).trans
      (pow_le_pow_add_one k _ _ (x.canonBag_length_le_bagWidth_add_one ht))
  have hmerged_le :
      ((treeChildrenOf x t).foldl
        (fun acc c ↦ bvAnd acc
          (bvProjectAndLift k (x.canonBag c) (x.canonBag t) ((tables.drop c).headD [])))
        (validBagTable x.graph k (x.canonBag t))).length ≤ k ^ (x.bagWidth + 1) + 1 := by
    have hgen : ∀ (l : List ℕ) (acc : List Bool),
        acc.length ≤ k ^ (x.bagWidth + 1) + 1 →
        (l.foldl (fun acc c ↦ bvAnd acc
          (bvProjectAndLift k (x.canonBag c) (x.canonBag t)
            ((tables.drop c).headD []))) acc).length ≤
          k ^ (x.bagWidth + 1) + 1 := by
      intro l
      induction l with
      | nil => intro _ ha; exact ha
      | cons _ rest ih =>
        intro acc ha; simp only [List.foldl_cons]
        exact ih _ (by rw [bvAnd_length]; exact (Nat.min_le_left _ _).trans ha)
    exact hgen _ _ hbase_le
  rw [dpStep_eq_of_lt x k tables ht]
  intro tab htab
  rcases List.mem_append.mp htab with h1 | h2
  · exact hM tab (List.mem_of_mem_take h1)
  · rcases List.mem_cons.mp h2 with rfl | h3
    · exact hmerged_le
    · exact hM tab (List.mem_of_mem_drop h3)

private theorem computableInO_dpStep :
    ∃ D : ℕ, ComputableInO
      (fun q : ((MixedTreeDecompInstance × ℕ) × List (List Bool)) × ℕ ↦
        dpStep q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encMixedTreeDecompInstance encUnary) (encList encBits)) encUnary)
      (encList encBits)
      (fun q ↦
        (q.1.1.2 ^ (q.1.1.1.bagWidth + 1) + (encList encBits q.1.2).length + 1) *
          ((encMixedTreeDecompInstance q.1.1.1).length + q.1.1.2 + q.2 + 1) ^ D)
      (fun q ↦
        (q.1.1.2 ^ (q.1.1.1.bagWidth + 1) + (encList encBits q.1.2).length + 1) *
          ((encMixedTreeDecompInstance q.1.1.1).length + q.1.1.2 + q.2 + 1) ^ D) := by
  obtain ⟨Dbag, hbag⟩ := computableInO_validBagTable
  obtain ⟨Dpl, hpl⟩ := computableInO_bvProjectAndLift
  let encPar := encPair encMixedTreeDecompInstance encUnary
  let encTabs := encList encBits
  let encQ := encPair (encPair encPar encTabs) encUnary
  let Q := ((MixedTreeDecompInstance × ℕ) × List (List Bool)) × ℕ
  let encSmall := encPair encPar encUnary
  let Small := (MixedTreeDecompInstance × ℕ) × ℕ
  have hsmall : ComputableInO (fun q : Q ↦ (q.1.1, q.2)) encQ encSmall
      (fun q ↦ (encQ q).length) (fun q ↦ (encQ q).length) := by
    have h1 := (ComputableInO.fst encPar encTabs).comp_linear
      (ComputableInO.fst (encPair encPar encTabs) encUnary)
    have h2 := ComputableInO.snd (encPair encPar encTabs) encUnary
    exact (h1.prod h2).mono 4 (fun _ ↦ by dsimp only [encQ]; omega)
      (fun _ ↦ by dsimp only [encQ]; omega)
  have htabs : ComputableInO (fun q : Q ↦ q.1.2) encQ encTabs
      (fun q ↦ (encQ q).length) (fun q ↦ (encQ q).length) :=
    (ComputableInO.snd encPar encTabs).comp_linear
      (ComputableInO.fst (encPair encPar encTabs) encUnary)
  have ht_proj : ComputableInO (fun q : Q ↦ q.2) encQ encUnary
      (fun q ↦ (encQ q).length) (fun q ↦ (encQ q).length) :=
    ComputableInO.snd (encPair encPar encTabs) encUnary
  -- Poly-time extractions on `Small`:
  have hbagArg_poly : ComputableInPolyTime
      (fun p : (MixedTreeDecompInstance × ℕ) × ℕ ↦ ((p.1.1.graph, p.1.2), p.1.1.canonBag p.2))
      encSmall (encPair (encPair encMixedGraphInstance encUnary) (encList encNat)) :=
    ((by fun_prop : ComputableInPolyTime
        (fun p : (MixedTreeDecompInstance × ℕ) × ℕ ↦ p.1.1.graph) encSmall
        encMixedGraphInstance).prod (by fun_prop)).prod
      (computableInPolyTime_canonBag.comp
        (by fun_prop : ComputableInPolyTime
          (fun p : (MixedTreeDecompInstance × ℕ) × ℕ ↦ (p.1.1, p.2)) encSmall
          (encPair encMixedTreeDecompInstance encUnary)))
  have hch_poly : ComputableInPolyTime
      (fun p : (MixedTreeDecompInstance × ℕ) × ℕ ↦ treeChildrenOf p.1.1 p.2)
      encSmall (encList encUnary) :=
    computableInPolyTime_treeChildrenOf.comp
      (by fun_prop : ComputableInPolyTime
        (fun p : (MixedTreeDecompInstance × ℕ) × ℕ ↦ (p.1.1, p.2)) encSmall
        (encPair encMixedTreeDecompInstance encUnary))
  have hcond_poly : ComputableInPolyTime
      (fun p : (MixedTreeDecompInstance × ℕ) × ℕ ↦ decide (p.2 < p.1.1.bags.length))
      encSmall encBool :=
    ComputableInPolyTime.unary_lt' (by fun_prop) (by fun_prop)
  obtain ⟨D1, hbagArgO⟩ := computableInO_comp_poly hbagArg_poly hsmall
  obtain ⟨D2, hchO⟩ := computableInO_comp_poly hch_poly hsmall
  obtain ⟨D3, hcondO⟩ := computableInO_comp_poly hcond_poly hsmall
  obtain ⟨c_ba, d_ba, hba_len⟩ := hbagArg_poly.polyBounded_length.exists_le
  obtain ⟨c_ch, d_ch, hch_len⟩ := hch_poly.polyBounded_length.exists_le
  have hbaseO := hbag.comp hbagArgO
  -- Inner fold over children `c ∈ treeChildrenOf x t`:
  let encInStep := encPair (encPair encQ encBits) encUnary
  let InStep := (Q × List Bool) × ℕ
  have hq_in : ComputableInO (fun s : InStep ↦ s.1.1) encInStep encQ
      (fun s ↦ (encInStep s).length) (fun s ↦ (encInStep s).length) :=
    (ComputableInO.fst encQ encBits).comp_linear (ComputableInO.fst (encPair encQ encBits) encUnary)
  have hacc_in : ComputableInO (fun s : InStep ↦ s.1.2) encInStep encBits
      (fun s ↦ (encInStep s).length) (fun s ↦ (encInStep s).length) :=
    (ComputableInO.snd encQ encBits).comp_linear (ComputableInO.fst (encPair encQ encBits) encUnary)
  have hc_in : ComputableInO (fun s : InStep ↦ s.2) encInStep encUnary
      (fun s ↦ (encInStep s).length) (fun s ↦ (encInStep s).length) :=
    ComputableInO.snd (encPair encQ encBits) encUnary
  have htabs_in : ComputableInO (fun s : InStep ↦ s.1.1.1.2) encInStep encTabs
      (fun s ↦ (encInStep s).length) (fun s ↦ (encInStep s).length) :=
    htabs.comp_linear hq_in
  have hchildTab : ComputableInO (fun s : InStep ↦ (s.1.1.1.2.drop s.2).headD [])
      encInStep encBits
      (fun s ↦ 4 * (encInStep s).length + 4)
      (fun s ↦ 4 * (encInStep s).length + 4) := by
    have hdrop := ComputableInO.drop' htabs_in hc_in
    have hhd := (ComputableInO.headD' (enc := encBits) []).comp_linear hdrop
    exact hhd.mono 4 (fun s ↦ by
        have h1 : (encTabs s.1.1.1.2).length ≤ (encInStep s).length := by
          enc_len [encInStep, encQ, encTabs]
        have h2 : (encUnary s.2).length ≤ (encInStep s).length := by enc_len [encInStep]
        dsimp only [encTabs] at h1
        simp only [length_encPair]; omega)
      (fun s ↦ by
        have h1 : (encTabs s.1.1.1.2).length ≤ (encInStep s).length := by
          enc_len [encInStep, encQ, encTabs]
        have h2 : (encUnary s.2).length ≤ (encInStep s).length := by enc_len [encInStep]
        dsimp only [encTabs] at h1
        simp only [length_encPair]; omega)
  let encSmallC := encPair encSmall encUnary
  let SmallC := Small × ℕ
  have hsmallC : ComputableInO (fun s : InStep ↦ ((s.1.1.1.1, s.1.1.2), s.2)) encInStep encSmallC
      (fun s ↦ (encInStep s).length) (fun s ↦ (encInStep s).length) :=
    ((hsmall.comp_linear hq_in).prod hc_in).mono 4 (fun _ ↦ by dsimp only [encInStep]; omega)
      (fun _ ↦ by dsimp only [encInStep]; omega)
  have hplArg_poly : ComputableInPolyTime
      (fun p : ((MixedTreeDecompInstance × ℕ) × ℕ) × ℕ ↦
        ((p.1.1.2, p.1.1.1.canonBag p.2), p.1.1.1.canonBag p.1.2))
      encSmallC (encPair (encPair encUnary (encList encNat)) (encList encNat)) :=
    ((by fun_prop : ComputableInPolyTime
        (fun p : ((MixedTreeDecompInstance × ℕ) × ℕ) × ℕ ↦ p.1.1.2) encSmallC encUnary).prod
      (computableInPolyTime_canonBag.comp
        (by fun_prop : ComputableInPolyTime
          (fun p : ((MixedTreeDecompInstance × ℕ) × ℕ) × ℕ ↦ (p.1.1.1, p.2)) encSmallC
          (encPair encMixedTreeDecompInstance encUnary)))).prod
      (computableInPolyTime_canonBag.comp
        (by fun_prop : ComputableInPolyTime
          (fun p : ((MixedTreeDecompInstance × ℕ) × ℕ) × ℕ ↦ (p.1.1.1, p.1.2)) encSmallC
          (encPair encMixedTreeDecompInstance encUnary)))
  obtain ⟨D4, hplArgO⟩ := computableInO_comp_poly hplArg_poly hsmallC
  obtain ⟨c_pl, d_pl, hpl_len⟩ := hplArg_poly.polyBounded_length.exists_le
  have hpl_s := hpl.comp (hplArgO.prod hchildTab)
  have hinStep := computableInO_bvAnd.comp (hacc_in.prod hpl_s)
  -- Bound the inner fold using `ComputableInO.foldlWith`:
  have hfold_acc_le : ∀ (q : Q) (l : List ℕ),
      (l.foldl (fun acc c ↦
          bvAnd acc (bvProjectAndLift q.1.1.2 (q.1.1.1.canonBag c) (q.1.1.1.canonBag q.2)
            ((q.1.2.drop c).headD [])))
        (validBagTable q.1.1.1.graph q.1.1.2 (q.1.1.1.canonBag q.2))).length ≤
        q.1.1.2 ^ (q.1.1.1.canonBag q.2).length := by
    intro q l
    have hgen : ∀ (l : List ℕ) (acc : List Bool),
        acc.length ≤ q.1.1.2 ^ (q.1.1.1.canonBag q.2).length →
        (l.foldl (fun acc c ↦
          bvAnd acc (bvProjectAndLift q.1.1.2 (q.1.1.1.canonBag c) (q.1.1.1.canonBag q.2)
            ((q.1.2.drop c).headD []))) acc).length ≤ q.1.1.2 ^ (q.1.1.1.canonBag q.2).length := by
      intro l; induction l with
      | nil => intro _ ha; exact ha
      | cons _ rest ih =>
        intro acc ha; simp only [List.foldl_cons]
        exact ih _ (by rw [bvAnd_length]; exact (Nat.min_le_left _ _).trans ha)
    exact hgen l _ (validBagTable_length_le _ _ _)
  have hcanon_le : ∀ (x : MixedTreeDecompInstance) (t : ℕ),
      (x.canonBag t).length ≤ x.bagWidth + 1 := fun x t ↦ by
    by_cases ht : t < x.bags.length
    · exact x.canonBag_length_le_bagWidth_add_one ht
    · rw [x.canonBag_eq_nil_of_le (by omega)]; simp
  have hcanon_pow : ∀ (x : MixedTreeDecompInstance) (k t : ℕ),
      k ^ (x.canonBag t).length ≤ k ^ (x.bagWidth + 1) + 1 := fun x k t ↦
    pow_le_pow_add_one k _ _ (hcanon_le x t)
  set Dstep := max D4 (Dpl * d_pl + d_pl) + 3
  set Cstep := 64 * (c_pl + 4) ^ (Dpl + 1) + 200
  have hinStep_bd : ∀ (q : Q) (i : ℕ) (hi : i < (treeChildrenOf q.1.1.1 q.2).length),
      let c := (treeChildrenOf q.1.1.1 q.2)[i]
      let acc := ((treeChildrenOf q.1.1.1 q.2).take i).foldl
        (fun acc c ↦ bvAnd acc
          (bvProjectAndLift q.1.1.2 (q.1.1.1.canonBag c) (q.1.1.1.canonBag q.2)
            ((q.1.2.drop c).headD [])))
        (validBagTable q.1.1.1.graph q.1.1.2 (q.1.1.1.canonBag q.2))
      let sIn : InStep := ((q, acc), c)
      (encInStep sIn).length +
        ((encInStep sIn).length + ((encSmallC ((q.1.1, q.2), c)).length + 1) ^ D4 +
          (4 * (encInStep sIn).length + 4) +
          (q.1.1.2 ^ (q.1.1.1.canonBag c).length + q.1.1.2 ^ (q.1.1.1.canonBag q.2).length +
            ((q.1.2.drop c).headD []).length + 1) *
          (q.1.1.2 + (encList encNat (q.1.1.1.canonBag c)).length +
            (encList encNat (q.1.1.1.canonBag q.2)).length + 1) ^ Dpl) +
        (acc.length +
          (bvProjectAndLift q.1.1.2 (q.1.1.1.canonBag c) (q.1.1.1.canonBag q.2)
            ((q.1.2.drop c).headD [])).length) ≤
      Cstep * (q.1.1.2 ^ (q.1.1.1.bagWidth + 1) + (encTabs q.1.2).length + 1) *
        (16 * ((encMixedTreeDecompInstance q.1.1.1).length + q.1.1.2 + q.2 + 1)) ^ Dstep := by
    rintro ⟨⟨⟨x, k⟩, tabs⟩, t⟩ i hi
    set c := (treeChildrenOf x t)[i]
    have hacc_le : (((treeChildrenOf x t).take i).foldl
        (fun acc c ↦ bvAnd acc
          (bvProjectAndLift k (x.canonBag c) (x.canonBag t) ((tabs.drop c).headD [])))
        (validBagTable x.graph k (x.canonBag t))).length ≤ k ^ (x.bagWidth + 1) + 1 :=
      (hfold_acc_le (((x, k), tabs), t) _).trans (hcanon_pow x k t)
    generalize ((treeChildrenOf x t).take i).foldl
      (fun acc c ↦ bvAnd acc
        (bvProjectAndLift k (x.canonBag c) (x.canonBag t) ((tabs.drop c).headD [])))
      (validBagTable x.graph k (x.canonBag t)) = acc at hacc_le ⊢
    set S := (encMixedTreeDecompInstance x).length + k + t + 1
    set M := k ^ (x.bagWidth + 1) + (encTabs tabs).length + 1
    have hc_lt : c < x.bags.length := treeChildrenOf_lt x t c (List.getElem_mem hi)
    have hbags_le : x.bags.length ≤ (encMixedTreeDecompInstance x).length := x.length_bags_le_enc
    have hS1 : 1 ≤ S := by dsimp only [S]; omega
    have hM1 : 1 ≤ M := by dsimp only [M]; omega
    have h16S1 : 1 ≤ 16 * S := by omega
    have hSmC : (encSmallC (((x, k), t), c)).length + 1 ≤ 16 * S := by
      simp only [encSmallC, encSmall, encPar, length_encPair, encUnary_apply, List.length_replicate,
        S]
      omega
    have hStepL : (encInStep (((((x, k), tabs), t), acc), c)).length ≤ 64 * S + 16 * M := by
      simp only [encInStep, encQ, encPar, length_encPair, encUnary_apply, encBits_apply,
        List.length_replicate, S, M]
      omega
    have hctab_le : ((tabs.drop c).headD []).length ≤ (encTabs tabs).length := by
      by_cases hct : c < tabs.length
      · rw [drop_headD_eq_getElem hct]
        have hmem : tabs[c] ∈ tabs := List.getElem_mem hct
        have hgen : ∀ (l : List (List Bool)) (b : List Bool), b ∈ l →
            b.length ≤ (encList encBits l).length := by
          intro l; induction l with
          | nil => intro _ h; exact nomatch h
          | cons a rest ih =>
            intro b hb
            simp only [encList_cons, List.length_append, length_frame, encBits_apply]
            rcases List.mem_cons.mp hb with rfl | hr
            · omega
            · exact (ih b hr).trans (by omega)
        exact hgen tabs _ hmem
      · rw [List.drop_eq_nil_of_le (by omega)]; simp
    have hpow_c := hcanon_pow x k c
    have hpow_t := hcanon_pow x k t
    have hpl_out :
        (bvProjectAndLift k (x.canonBag c) (x.canonBag t) ((tabs.drop c).headD [])).length ≤
          3 * M :=
      (bvProjectAndLift_length_le k _ _ _).trans (by dsimp only [M]; omega)
    have hpl_arg_le : k + (encList encNat (x.canonBag c)).length +
        (encList encNat (x.canonBag t)).length + 1 ≤
        (c_pl + 4) * (16 * S) ^ d_pl := by
      have h1 := hpl_len (((x, k), t), c)
      dsimp only at h1
      have h2 : k + (encList encNat (x.canonBag c)).length +
          (encList encNat (x.canonBag t)).length ≤
          (encPair (encPair encUnary (encList encNat)) (encList encNat)
            ((k, x.canonBag c), x.canonBag t)).length := by
        simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
      have h3 : ((encSmallC (((x, k), t), c)).length + 1) ^ d_pl ≤ (16 * S) ^ d_pl :=
        Nat.pow_le_pow_left hSmC d_pl
      have h4 : 1 ≤ (16 * S) ^ d_pl := Nat.one_le_pow _ _ h16S1
      calc k + (encList encNat (x.canonBag c)).length + (encList encNat (x.canonBag t)).length + 1
          ≤ c_pl * ((encSmallC (((x, k), t), c)).length + 1) ^ d_pl + 1 := by omega
        _ ≤ c_pl * (16 * S) ^ d_pl + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ h3) 1
        _ ≤ (c_pl + 4) * (16 * S) ^ d_pl := by
            have : (c_pl + 4) * (16 * S) ^ d_pl = c_pl * (16 * S) ^ d_pl + 4 * (16 * S) ^ d_pl := by
              ring
            omega
    have hpl_pow : (k + (encList encNat (x.canonBag c)).length +
        (encList encNat (x.canonBag t)).length + 1) ^ Dpl ≤
        (c_pl + 4) ^ (Dpl + 1) * (16 * S) ^ Dstep := by
      calc _ ≤ ((c_pl + 4) * (16 * S) ^ d_pl) ^ Dpl := Nat.pow_le_pow_left hpl_arg_le Dpl
        _ = (c_pl + 4) ^ Dpl * ((16 * S) ^ d_pl) ^ Dpl := Nat.mul_pow _ _ _
        _ = (c_pl + 4) ^ Dpl * (16 * S) ^ (d_pl * Dpl) := by rw [← pow_mul]
        _ ≤ (c_pl + 4) ^ (Dpl + 1) * (16 * S) ^ Dstep :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
              (Nat.pow_le_pow_right h16S1 (by rw [Nat.mul_comm]; omega))
    have hpl_term : (k ^ (x.canonBag c).length + k ^ (x.canonBag t).length +
        ((tabs.drop c).headD []).length + 1) *
        (k + (encList encNat (x.canonBag c)).length +
          (encList encNat (x.canonBag t)).length + 1) ^ Dpl ≤
        4 * (c_pl + 4) ^ (Dpl + 1) * (M * (16 * S) ^ Dstep) := by
      calc _ ≤ (4 * M) * ((c_pl + 4) ^ (Dpl + 1) * (16 * S) ^ Dstep) :=
            Nat.mul_le_mul (by dsimp only [M]; omega) hpl_pow
        _ = 4 * (c_pl + 4) ^ (Dpl + 1) * (M * (16 * S) ^ Dstep) := by ring
    have hD4_le : ((encSmallC (((x, k), t), c)).length + 1) ^ D4 ≤ M * (16 * S) ^ Dstep :=
      ((Nat.pow_le_pow_left hSmC D4).trans (Nat.pow_le_pow_right h16S1 (by omega))).trans
        (Nat.le_mul_of_pos_left _ hM1)
    have h16_le : 16 * S ≤ M * (16 * S) ^ Dstep :=
      (Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ hM1)
    have hM_le : M ≤ M * (16 * S) ^ Dstep :=
      Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ h16S1)
    have hCstep_eq : Cstep * M * (16 * S) ^ Dstep =
        64 * (c_pl + 4) ^ (Dpl + 1) * (M * (16 * S) ^ Dstep) + 200 * (M * (16 * S) ^ Dstep) := by
      dsimp only [Cstep]; ring
    have h4_le_64 : 4 * (c_pl + 4) ^ (Dpl + 1) * (M * (16 * S) ^ Dstep) ≤
        64 * (c_pl + 4) ^ (Dpl + 1) * (M * (16 * S) ^ Dstep) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    dsimp only
    rw [hCstep_eq]
    omega
  have hmerged := ComputableInO.foldlWith
    (par := id)
    (list := fun q : Q ↦ treeChildrenOf q.1.1.1 q.2)
    (init := fun q : Q ↦ validBagTable q.1.1.1.graph q.1.1.2 (q.1.1.1.canonBag q.2))
    (step := fun q acc c ↦
      bvAnd acc (bvProjectAndLift q.1.1.2 (q.1.1.1.canonBag c) (q.1.1.1.canonBag q.2)
        ((q.1.2.drop c).headD [])))
    (ComputableInO.of_eq (f := id) (encIn := encQ) (encMid := encQ) fun _ ↦ rfl)
    hchO hbaseO hinStep
    (R := fun q ↦ Cstep * (q.1.1.2 ^ (q.1.1.1.bagWidth + 1) + (encTabs q.1.2).length + 1) *
      (16 * ((encMixedTreeDecompInstance q.1.1.1).length + q.1.1.2 + q.2 + 1)) ^ Dstep)
    (Q := fun q ↦ Cstep * (q.1.1.2 ^ (q.1.1.1.bagWidth + 1) + (encTabs q.1.2).length + 1) *
      (16 * ((encMixedTreeDecompInstance q.1.1.1).length + q.1.1.2 + q.2 + 1)) ^ Dstep)
    (B := fun q ↦ q.1.1.2 ^ (q.1.1.1.bagWidth + 1) + 1)
    (fun q i hi ↦ hinStep_bd q i hi)
    (fun q i hi ↦ hinStep_bd q i hi)
    (fun q i _ ↦ by
      simp only [encBits_apply]
      exact (hfold_acc_le q _).trans (hcanon_pow q.1.1.1 q.1.1.2 q.2))
  -- Assemble the spliced list `tables.take t ++ (merged :: tables.drop (t + 1))`:
  have htakeO := ComputableInO.take' htabs ht_proj
  have ht1O := ComputableInO.unarySucc'.comp_linear ht_proj
  have hdropO := ComputableInO.drop' htabs ht1O
  have hconsO := (ComputableInO.cons' (enc := encBits)).comp_linear (hmerged.prod hdropO)
  have hspliceO := ComputableInO.listAppend' htakeO hconsO
  have hall := hcondO.ite hspliceO htabs
  -- Collapse into a single `O((k ^ (bagWidth + 1) + |enc tables| + 1) * S ^ D)` bound:
  set D := max (max D1 (max D2 D3)) (max (Dstep + 2 * d_ch + 2) (Dbag * d_ba + d_ba + 2)) + 2
  set Ktot := (100 * (c_ch + 1) * (Cstep + c_ch + 10) * (c_ba + 4) ^ (Dbag + 1) + 200) * 16 ^ D
  have hts : ∀ q : Q,
      (encQ q).length + ((encSmall (q.1.1, q.2)).length + 1) ^ D3 +
        (if decide (q.2 < q.1.1.1.bags.length) = true then
          (encQ q).length + (encQ q).length +
            (encPair encTabs encUnary (q.1.2, q.2)).length +
          ((encQ q).length +
            ((encQ q).length + ((encSmall (q.1.1, q.2)).length + 1) ^ D2) +
            ((encQ q).length + ((encSmall (q.1.1, q.2)).length + 1) ^ D1 +
              (q.1.1.2 ^ (q.1.1.1.canonBag q.2).length + 1) *
                ((encPair (encPair encMixedGraphInstance encUnary) (encList encNat)
                  ((q.1.1.1.graph, q.1.1.2), q.1.1.1.canonBag q.2)).length + 1) ^ Dbag) +
            ((treeChildrenOf q.1.1.1 q.2).length + 1) *
              (Cstep * (q.1.1.2 ^ (q.1.1.1.bagWidth + 1) + (encTabs q.1.2).length + 1) *
                  (16 * ((encMixedTreeDecompInstance q.1.1.1).length + q.1.1.2 + q.2 + 1)) ^ Dstep +
                (q.1.1.2 ^ (q.1.1.1.bagWidth + 1) + 1) + (encQ (id q)).length +
                (encList encUnary (treeChildrenOf q.1.1.1 q.2)).length) +
            ((encQ q).length + (encQ q).length +
              (encPair encTabs encUnary (q.1.2, q.2 + 1)).length))
        else (encQ q).length) ≤
      Ktot * ((q.1.1.2 ^ (q.1.1.1.bagWidth + 1) + (encTabs q.1.2).length + 1) *
        ((encMixedTreeDecompInstance q.1.1.1).length + q.1.1.2 + q.2 + 1) ^ D + 1) := by
    rintro ⟨⟨⟨x, k⟩, tabs⟩, t⟩
    set q : Q := (((x, k), tabs), t)
    set S := (encMixedTreeDecompInstance x).length + k + t + 1
    set M := k ^ (x.bagWidth + 1) + (encTabs tabs).length + 1
    have hS1 : 1 ≤ S := by dsimp only [S]; omega
    have hM1 : 1 ≤ M := by dsimp only [M]; omega
    have h16pos : 1 ≤ 16 ^ D := Nat.one_le_pow _ _ (by decide)
    have hSD : ∀ e ≤ D, S ^ e ≤ S ^ D := fun e he ↦ Nat.pow_le_pow_right hS1 he
    have hMS_pos : S ^ D ≤ M * S ^ D := Nat.le_mul_of_pos_left _ hM1
    have hM_le : M ≤ M * S ^ D := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hS1)
    have hSm_le : (encSmall ((x, k), t)).length + 1 ≤ 16 * S := by
      simp only [encSmall, encPar, length_encPair, encUnary_apply, List.length_replicate, S]; omega
    have hEncQ : (encQ q).length ≤ 32 * S + 4 * M := by
      simp only [encQ, encPar, q, length_encPair, encUnary_apply, List.length_replicate, S, M]
      omega
    have hPair1 : (encPair encTabs encUnary (tabs, t)).length ≤ 2 * M + S := by
      simp only [length_encPair, encUnary_apply, List.length_replicate, S, M]; omega
    have hPair2 : (encPair encTabs encUnary (tabs, t + 1)).length ≤ 2 * M + 2 * S := by
      simp only [length_encPair, encUnary_apply, List.length_replicate, S, M]; omega
    have hSm_pow : ∀ e ≤ D, ((encSmall ((x, k), t)).length + 1) ^ e ≤ 16 ^ D * S ^ D :=
      fun e he ↦ by
        calc _ ≤ (16 * S) ^ e := Nat.pow_le_pow_left hSm_le e
          _ = 16 ^ e * S ^ e := Nat.mul_pow _ _ _
          _ ≤ 16 ^ D * S ^ D := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) he) (hSD e he)
    have h16_le : 16 * S ≤ 16 ^ D * (M * S ^ D) := by
      have h1 : S ≤ M * S ^ D := (Nat.le_self_pow (by omega) S).trans hMS_pos
      have h2 : 16 ≤ 16 ^ D := Nat.le_self_pow (by omega) 16
      exact Nat.mul_le_mul h2 h1
    have hSD_16 : 16 ^ D * S ^ D ≤ 16 ^ D * (M * S ^ D) := Nat.mul_le_mul_left _ hMS_pos
    have hM_16 : M * S ^ D ≤ 16 ^ D * (M * S ^ D) := Nat.le_mul_of_pos_left _ h16pos
    have hD1 := (hSm_pow D1 (by omega)).trans hSD_16
    have hD2 := (hSm_pow D2 (by omega)).trans hSD_16
    have hD3 := (hSm_pow D3 (by omega)).trans hSD_16
    have hba_bound :
        (k ^ (x.canonBag t).length + 1) *
          ((encPair (encPair encMixedGraphInstance encUnary) (encList encNat)
            ((x.graph, k), x.canonBag t)).length + 1) ^ Dbag ≤
        2 * (c_ba + 4) ^ (Dbag + 1) * (16 ^ D * (M * S ^ D)) := by
      have h1 := hba_len ((x, k), t)
      dsimp only at h1
      have h2 : (encPair (encPair encMixedGraphInstance encUnary) (encList encNat)
            ((x.graph, k), x.canonBag t)).length + 1 ≤ (c_ba + 4) * (16 * S) ^ d_ba := by
        have h3 : ((encSmall ((x, k), t)).length + 1) ^ d_ba ≤ (16 * S) ^ d_ba :=
          Nat.pow_le_pow_left hSm_le d_ba
        have h4 : 1 ≤ (16 * S) ^ d_ba := Nat.one_le_pow _ _ (by omega)
        have hsp : (c_ba + 4) * (16 * S) ^ d_ba = c_ba * (16 * S) ^ d_ba + 4 * (16 * S) ^ d_ba := by
          ring
        have hmul := Nat.mul_le_mul_left c_ba h3
        omega
      have hpow : ((encPair (encPair encMixedGraphInstance encUnary) (encList encNat)
            ((x.graph, k), x.canonBag t)).length + 1) ^ Dbag ≤
          (c_ba + 4) ^ (Dbag + 1) * (16 ^ D * S ^ D) := by
        calc _ ≤ ((c_ba + 4) * (16 * S) ^ d_ba) ^ Dbag := Nat.pow_le_pow_left h2 Dbag
          _ = (c_ba + 4) ^ Dbag * (16 * S) ^ (d_ba * Dbag) := by rw [Nat.mul_pow, ← pow_mul]
          _ = (c_ba + 4) ^ Dbag * (16 ^ (d_ba * Dbag) * S ^ (d_ba * Dbag)) := by rw [Nat.mul_pow]
          _ ≤ (c_ba + 4) ^ (Dbag + 1) * (16 ^ D * S ^ D) :=
              Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
                (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_comm]; omega))
                  (hSD _ (by rw [Nat.mul_comm]; omega)))
      have hcp := hcanon_pow x k t
      calc _ ≤ (2 * M) * ((c_ba + 4) ^ (Dbag + 1) * (16 ^ D * S ^ D)) :=
            Nat.mul_le_mul (by dsimp only [M]; omega) hpow
        _ = 2 * (c_ba + 4) ^ (Dbag + 1) * (16 ^ D * (M * S ^ D)) := by ring
    have hch_enc : (encList encUnary (treeChildrenOf x t)).length ≤ c_ch * (16 * S) ^ d_ch :=
      (hch_len ((x, k), t)).trans (Nat.mul_le_mul_left c_ch (Nat.pow_le_pow_left hSm_le d_ch))
    have hch_len_le : (treeChildrenOf x t).length + 1 ≤ (c_ch + 1) * (16 * S) ^ d_ch := by
      have h1 := (length_le_length_encList encUnary (treeChildrenOf x t)).trans hch_enc
      have h2 : 1 ≤ (16 * S) ^ d_ch := Nat.one_le_pow _ _ (by omega)
      have hsp : (c_ch + 1) * (16 * S) ^ d_ch = c_ch * (16 * S) ^ d_ch + (16 * S) ^ d_ch := by ring
      omega
    have hfold_prod : ((treeChildrenOf x t).length + 1) *
        (Cstep * M * (16 * S) ^ Dstep + (k ^ (x.bagWidth + 1) + 1) + (encQ q).length +
          (encList encUnary (treeChildrenOf x t)).length) ≤
        (c_ch + 1) * (Cstep + c_ch + 10) * (16 ^ D * (M * S ^ D)) := by
      have hinner : Cstep * M * (16 * S) ^ Dstep + (k ^ (x.bagWidth + 1) + 1) + (encQ q).length +
          (encList encUnary (treeChildrenOf x t)).length ≤
          (Cstep + c_ch + 10) * (M * (16 * S) ^ (max Dstep d_ch + 1)) := by
        have h161 : 1 ≤ 16 * S := by omega
        have hA : Cstep * M * (16 * S) ^ Dstep ≤ Cstep * (M * (16 * S) ^ (max Dstep d_ch + 1)) := by
          calc _ = Cstep * (M * (16 * S) ^ Dstep) := by ring
            _ ≤ Cstep * (M * (16 * S) ^ (max Dstep d_ch + 1)) :=
                Nat.mul_le_mul_left Cstep
                  (Nat.mul_le_mul_left M (Nat.pow_le_pow_right h161 (by omega)))
        have hB : (encList encUnary (treeChildrenOf x t)).length ≤
            c_ch * (M * (16 * S) ^ (max Dstep d_ch + 1)) :=
          hch_enc.trans (Nat.mul_le_mul_left c_ch
            ((Nat.pow_le_pow_right h161 (by omega)).trans (Nat.le_mul_of_pos_left _ hM1)))
        have hC : 16 * S ≤ M * (16 * S) ^ (max Dstep d_ch + 1) :=
          (Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ hM1)
        have hD : M ≤ M * (16 * S) ^ (max Dstep d_ch + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ h161)
        have hsp : (Cstep + c_ch + 10) * (M * (16 * S) ^ (max Dstep d_ch + 1)) =
            Cstep * (M * (16 * S) ^ (max Dstep d_ch + 1)) +
            c_ch * (M * (16 * S) ^ (max Dstep d_ch + 1)) +
            10 * (M * (16 * S) ^ (max Dstep d_ch + 1)) := by ring
        have hkm : k ^ (x.bagWidth + 1) + 1 ≤ M := by dsimp only [M]; omega
        omega
      calc _ ≤ ((c_ch + 1) * (16 * S) ^ d_ch) *
              ((Cstep + c_ch + 10) * (M * (16 * S) ^ (max Dstep d_ch + 1))) :=
            Nat.mul_le_mul hch_len_le hinner
        _ = (c_ch + 1) * (Cstep + c_ch + 10) *
              (M * ((16 * S) ^ d_ch * (16 * S) ^ (max Dstep d_ch + 1))) := by ring
        _ = (c_ch + 1) * (Cstep + c_ch + 10) * (M * (16 * S) ^ (d_ch + (max Dstep d_ch + 1))) := by
            rw [← pow_add]
        _ ≤ (c_ch + 1) * (Cstep + c_ch + 10) * (M * (16 * S) ^ D) :=
            Nat.mul_le_mul_left _
              (Nat.mul_le_mul_left M (Nat.pow_le_pow_right (by omega) (by omega)))
        _ = (c_ch + 1) * (Cstep + c_ch + 10) * (16 ^ D * (M * S ^ D)) := by rw [Nat.mul_pow]; ring
    have hM_le16 : M ≤ 16 ^ D * (M * S ^ D) := hM_le.trans hM_16
    have hK_ge : 80 * (16 ^ D * (M * S ^ D)) +
        2 * (c_ba + 4) ^ (Dbag + 1) * (16 ^ D * (M * S ^ D)) +
        (c_ch + 1) * (Cstep + c_ch + 10) * (16 ^ D * (M * S ^ D)) ≤
        Ktot * (M * S ^ D + 1) := by
      have hba1 : 1 ≤ (c_ba + 4) ^ (Dbag + 1) := Nat.one_le_pow _ _ (by omega)
      have hch1 : 1 ≤ (c_ch + 1) * (Cstep + c_ch + 10) := by
        have : 1 ≤ c_ch + 1 := Nat.succ_pos _
        have : 1 ≤ Cstep + c_ch + 10 := by omega
        nlinarith
      have hcoef : 80 + 2 * (c_ba + 4) ^ (Dbag + 1) + (c_ch + 1) * (Cstep + c_ch + 10) ≤
          100 * (c_ch + 1) * (Cstep + c_ch + 10) * (c_ba + 4) ^ (Dbag + 1) + 200 := by
        set P := (c_ch + 1) * (Cstep + c_ch + 10)
        set Q := (c_ba + 4) ^ (Dbag + 1)
        have hP : P ≤ P * Q := Nat.le_mul_of_pos_right P hba1
        have hQ : Q ≤ P * Q := Nat.le_mul_of_pos_left Q hch1
        have heq : 100 * (c_ch + 1) * (Cstep + c_ch + 10) * Q = 100 * (P * Q) := by
          dsimp only [P]; ring
        omega
      calc 80 * (16 ^ D * (M * S ^ D)) +
            2 * (c_ba + 4) ^ (Dbag + 1) * (16 ^ D * (M * S ^ D)) +
            (c_ch + 1) * (Cstep + c_ch + 10) * (16 ^ D * (M * S ^ D))
          = (80 + 2 * (c_ba + 4) ^ (Dbag + 1) + (c_ch + 1) * (Cstep + c_ch + 10)) *
              (16 ^ D * (M * S ^ D)) := by ring
        _ ≤ (100 * (c_ch + 1) * (Cstep + c_ch + 10) * (c_ba + 4) ^ (Dbag + 1) + 200) *
              (16 ^ D * (M * S ^ D)) := Nat.mul_le_mul_right _ hcoef
        _ ≤ Ktot * (M * S ^ D + 1) := by
            calc _ = Ktot * (M * S ^ D) := by dsimp only [Ktot]; ring
              _ ≤ Ktot * (M * S ^ D + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    dsimp only [id]
    change (encQ q).length + ((encSmall ((x, k), t)).length + 1) ^ D3 +
        (if decide (t < x.bags.length) = true then
          (encQ q).length + (encQ q).length + (encPair encTabs encUnary (tabs, t)).length +
          ((encQ q).length +
            ((encQ q).length + ((encSmall ((x, k), t)).length + 1) ^ D2) +
            ((encQ q).length + ((encSmall ((x, k), t)).length + 1) ^ D1 +
              (k ^ (x.canonBag t).length + 1) *
                ((encPair (encPair encMixedGraphInstance encUnary) (encList encNat)
                  ((x.graph, k), x.canonBag t)).length + 1) ^ Dbag) +
            ((treeChildrenOf x t).length + 1) *
              (Cstep * M * (16 * S) ^ Dstep + (k ^ (x.bagWidth + 1) + 1) + (encQ q).length +
                (encList encUnary (treeChildrenOf x t)).length) +
            ((encQ q).length + (encQ q).length + (encPair encTabs encUnary (tabs, t + 1)).length))
        else (encQ q).length) ≤ Ktot * (M * S ^ D + 1)
    split_ifs <;> omega
  refine ⟨D, (hall.of_enc_eq fun _ ↦ rfl).mono Ktot (fun q ↦ hts q) (fun q ↦ ?_)⟩
  have h1 := hts q
  have hle : Cstep * (q.1.1.2 ^ (q.1.1.1.bagWidth + 1) + (encTabs q.1.2).length + 1) *
        (16 * ((encMixedTreeDecompInstance q.1.1.1).length + q.1.1.2 + q.2 + 1)) ^ Dstep +
      (q.1.1.2 ^ (q.1.1.1.bagWidth + 1) + 1) + (encQ (id q)).length +
      (encList encUnary (treeChildrenOf q.1.1.1 q.2)).length ≤
      ((treeChildrenOf q.1.1.1 q.2).length + 1) *
        (Cstep * (q.1.1.2 ^ (q.1.1.1.bagWidth + 1) + (encTabs q.1.2).length + 1) *
            (16 * ((encMixedTreeDecompInstance q.1.1.1).length + q.1.1.2 + q.2 + 1)) ^ Dstep +
          (q.1.1.2 ^ (q.1.1.1.bagWidth + 1) + 1) + (encQ (id q)).length +
          (encList encUnary (treeChildrenOf q.1.1.1 q.2)).length) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  dsimp only [Function.comp_def, encTabs, id_eq] at h1 hle ⊢
  split_ifs at h1 ⊢ <;> omega

private theorem computableInO_twDPRun :
    ∃ D : ℕ, ComputableInO
      (fun p : MixedTreeDecompInstance × ℕ ↦ twDPRun p.1 p.2)
      (encPair encMixedTreeDecompInstance encUnary) encBool
      (fun p ↦ (p.2 ^ (p.1.bagWidth + 1) + 1) *
        ((encMixedTreeDecompInstance p.1).length + p.2 + 1) ^ D)
      (fun p ↦ (p.2 ^ (p.1.bagWidth + 1) + 1) *
        ((encMixedTreeDecompInstance p.1).length + p.2 + 1) ^ D) := by
  obtain ⟨Dstep, hstep⟩ := computableInO_dpStep
  let encP := encPair encMixedTreeDecompInstance encUnary
  let P := MixedTreeDecompInstance × ℕ
  let encTabs := encList encBits
  have hpo_poly : ComputableInPolyTime (fun p : P ↦ treePostOrder p.1) encP (encList encUnary) :=
    computableInPolyTime_treePostOrder.comp (by fun_prop)
  have hinit_poly :
      ComputableInPolyTime (fun p : P ↦ List.replicate p.1.bags.length ([] : List Bool))
        encP encTabs :=
    ComputableInPolyTime.replicate (by fun_prop) (ComputableInPolyTime.const [])
  obtain ⟨D1, hpoO⟩ := computableInO_comp_poly hpo_poly
    (ComputableInO.of_eq (f := id) (encIn := encP) (encMid := encP) fun _ ↦ rfl)
  obtain ⟨D2, hinitO⟩ := computableInO_comp_poly hinit_poly
    (ComputableInO.of_eq (f := id) (encIn := encP) (encMid := encP) fun _ ↦ rfl)
  obtain ⟨c_po, d_po, hpo_len⟩ := hpo_poly.polyBounded_length.exists_le
  have hfold_tabs_bounds : ∀ (x : MixedTreeDecompInstance) (k : ℕ) (l : List ℕ),
      (∀ t ∈ l, t < x.bags.length) →
      let tabs := l.foldl (dpStep x k) (List.replicate x.bags.length [])
      tabs.length = x.bags.length ∧
        ∀ tab ∈ tabs, tab.length ≤ k ^ (x.bagWidth + 1) + 1 := by
    intro x k l hl
    have hgen : ∀ (tabs : List (List Bool)),
        tabs.length = x.bags.length →
        (∀ tab ∈ tabs, tab.length ≤ k ^ (x.bagWidth + 1) + 1) →
        let res := l.foldl (dpStep x k) tabs
        res.length = x.bags.length ∧ ∀ tab ∈ res, tab.length ≤ k ^ (x.bagWidth + 1) + 1 := by
      induction l with
      | nil => intro tabs h1 h2; exact ⟨h1, h2⟩
      | cons t rest ih =>
        intro tabs h1 h2
        simp only [List.foldl_cons]
        have ht := hl t List.mem_cons_self
        exact ih (fun u hu ↦ hl u (List.mem_cons_of_mem t hu)) _
          (dpStep_length x k tabs t h1) (dpStep_table_entry_le x k tabs t h2 ht)
    exact hgen _ (List.length_replicate) (fun tab htab ↦ by
      rw [List.mem_replicate.mp htab |>.2]; exact Nat.zero_le _)
  have hB_enc : ∀ (x : MixedTreeDecompInstance) (k i : ℕ),
      (encTabs (((treePostOrder x).take i).foldl (dpStep x k)
        (List.replicate x.bags.length []))).length ≤
      4 * ((encMixedTreeDecompInstance x).length + 1) * (k ^ (x.bagWidth + 1) + 1) := by
    intro x k i
    obtain ⟨hl, hm⟩ := hfold_tabs_bounds x k ((treePostOrder x).take i)
      fun t ht ↦ (treePostOrder_nodup_lt x).2 t (List.mem_of_mem_take ht)
    have h1 := encList_bits_length_le _ _ hm
    rw [hl] at h1
    have h2 : x.bags.length ≤ (encMixedTreeDecompInstance x).length := x.length_bags_le_enc
    have h3 : 2 * (k ^ (x.bagWidth + 1) + 1) + 2 ≤ 4 * (k ^ (x.bagWidth + 1) + 1) := by omega
    calc _ ≤ x.bags.length * (2 * (k ^ (x.bagWidth + 1) + 1) + 2) := h1
      _ ≤ ((encMixedTreeDecompInstance x).length + 1) * (4 * (k ^ (x.bagWidth + 1) + 1)) :=
          Nat.mul_le_mul (by omega) h3
      _ = 4 * ((encMixedTreeDecompInstance x).length + 1) * (k ^ (x.bagWidth + 1) + 1) := by ring
  have hstep_bd : ∀ (p : P) (i : ℕ) (hi : i < (treePostOrder p.1).length),
      let tabs := ((treePostOrder p.1).take i).foldl (dpStep p.1 p.2)
        (List.replicate p.1.bags.length [])
      (p.2 ^ (p.1.bagWidth + 1) + (encTabs tabs).length + 1) *
        ((encMixedTreeDecompInstance p.1).length + p.2 + (treePostOrder p.1)[i] + 1) ^ Dstep ≤
      8 * 2 ^ Dstep * (p.2 ^ (p.1.bagWidth + 1) + 1) *
        ((encMixedTreeDecompInstance p.1).length + p.2 + 1) ^ (Dstep + 1) := by
    rintro ⟨x, k⟩ i hi
    have htabs_le := hB_enc x k i
    generalize ((treePostOrder x).take i).foldl (dpStep x k)
      (List.replicate x.bags.length []) = tabs at htabs_le ⊢
    set S := (encMixedTreeDecompInstance x).length + k + 1
    set M := k ^ (x.bagWidth + 1) + 1
    have ht_lt : (treePostOrder x)[i] < x.bags.length :=
      (treePostOrder_nodup_lt x).2 _ (List.getElem_mem hi)
    have hbags_le := x.length_bags_le_enc
    have hbase : (encMixedTreeDecompInstance x).length + k + (treePostOrder x)[i] + 1 ≤ 2 * S := by
      dsimp only [S]; omega
    have hpow : ((encMixedTreeDecompInstance x).length + k + (treePostOrder x)[i] + 1) ^ Dstep ≤
        2 ^ Dstep * S ^ Dstep := by
      calc _ ≤ (2 * S) ^ Dstep := Nat.pow_le_pow_left hbase Dstep
        _ = 2 ^ Dstep * S ^ Dstep := Nat.mul_pow _ _ _
    have hlin : k ^ (x.bagWidth + 1) + (encTabs tabs).length + 1 ≤ 8 * M * S := by
      have h1 : 4 * ((encMixedTreeDecompInstance x).length + 1) * M ≤ 4 * S * M :=
        Nat.mul_le_mul_right M (Nat.mul_le_mul_left 4 (by dsimp only [S]; omega))
      have h2 : M ≤ S * M := Nat.le_mul_of_pos_left M (by dsimp only [S]; omega)
      have h3 : 8 * M * S = 8 * (S * M) := by ring
      have h4 : k ^ (x.bagWidth + 1) + (encTabs tabs).length + 1 = M + (encTabs tabs).length := by
        dsimp only [M]; omega
      nlinarith
    calc (k ^ (x.bagWidth + 1) + (encTabs tabs).length + 1) *
          ((encMixedTreeDecompInstance x).length + k + (treePostOrder x)[i] + 1) ^ Dstep
        ≤ (8 * M * S) * (2 ^ Dstep * S ^ Dstep) := Nat.mul_le_mul hlin hpow
      _ = 8 * 2 ^ Dstep * M * (S * S ^ Dstep) := by ring
      _ = 8 * 2 ^ Dstep * M * S ^ (Dstep + 1) := by rw [← pow_succ']
  have hfold := ComputableInO.foldlWith
    (par := id)
    (list := fun p : P ↦ treePostOrder p.1)
    (init := fun p : P ↦ List.replicate p.1.bags.length ([] : List Bool))
    (step := fun p tabs t ↦ dpStep p.1 p.2 tabs t)
    (ComputableInO.of_eq (f := id) (encIn := encP) (encMid := encP) fun _ ↦ rfl)
    hpoO hinitO hstep
    (R := fun p ↦ 8 * 2 ^ Dstep * (p.2 ^ (p.1.bagWidth + 1) + 1) *
      ((encMixedTreeDecompInstance p.1).length + p.2 + 1) ^ (Dstep + 1))
    (Q := fun p ↦ 8 * 2 ^ Dstep * (p.2 ^ (p.1.bagWidth + 1) + 1) *
      ((encMixedTreeDecompInstance p.1).length + p.2 + 1) ^ (Dstep + 1))
    (B := fun p ↦ 4 * ((encMixedTreeDecompInstance p.1).length + 1) *
      (p.2 ^ (p.1.bagWidth + 1) + 1))
    (fun p i hi ↦ hstep_bd p i hi)
    (fun p i hi ↦ hstep_bd p i hi)
    (fun p i _ ↦ hB_enc p.1 p.2 i)
  have hhead := (ComputableInO.headD' (enc := encBits) []).comp_linear hfold
  have hall := computableInO_bvAnyTrue.comp hhead
  set D := max (max D1 D2) (Dstep + 2 * d_po + 4) + 2
  set Ctot := (c_po + 1) * (8 * 2 ^ Dstep + c_po + 32) * 8 ^ D + 64
  have hts : ∀ p : P,
      (encP p).length + ((encP p).length + ((encP p).length + 1) ^ D1) +
        ((encP p).length + ((encP p).length + 1) ^ D2) +
        ((treePostOrder p.1).length + 1) *
          (8 * 2 ^ Dstep * (p.2 ^ (p.1.bagWidth + 1) + 1) *
              ((encMixedTreeDecompInstance p.1).length + p.2 + 1) ^ (Dstep + 1) +
            4 * ((encMixedTreeDecompInstance p.1).length + 1) * (p.2 ^ (p.1.bagWidth + 1) + 1) +
            (encP (id p)).length + (encList encUnary (treePostOrder p.1)).length) +
        (((treePostOrder p.1).foldl (dpStep p.1 p.2)
          (List.replicate p.1.bags.length [])).headD []).length ≤
      Ctot * ((p.2 ^ (p.1.bagWidth + 1) + 1) *
        ((encMixedTreeDecompInstance p.1).length + p.2 + 1) ^ D + 1) := by
    rintro ⟨x, k⟩
    set p : P := (x, k)
    have hhd_le : (((treePostOrder x).foldl (dpStep x k)
        (List.replicate x.bags.length [])).headD []).length ≤ k ^ (x.bagWidth + 1) + 1 := by
      obtain ⟨_, hm⟩ := hfold_tabs_bounds x k (treePostOrder x) (treePostOrder_nodup_lt x).2
      cases h : (treePostOrder x).foldl (dpStep x k) (List.replicate x.bags.length []) with
      | nil => simp
      | cons a _ => exact hm a (by rw [h]; exact List.mem_cons_self)
    generalize (((treePostOrder x).foldl (dpStep x k)
      (List.replicate x.bags.length [])).headD []) = hdTab at hhd_le ⊢
    set S := (encMixedTreeDecompInstance x).length + k + 1
    set M := k ^ (x.bagWidth + 1) + 1
    have hS1 : 1 ≤ S := by dsimp only [S]; omega
    have hM1 : 1 ≤ M := by dsimp only [M]; omega
    have hEncP : (encP p).length + 1 ≤ 4 * S := by
      simp only [encP, p, length_encPair, encUnary_apply, List.length_replicate, S]; omega
    have hSD : ∀ e ≤ D, S ^ e ≤ S ^ D := fun e he ↦ Nat.pow_le_pow_right hS1 he
    have h8D : 1 ≤ 8 ^ D := Nat.one_le_pow _ _ (by decide)
    have hPpow : ∀ e ≤ D, ((encP p).length + 1) ^ e ≤ 8 ^ D * (M * S ^ D) := fun e he ↦ by
      calc _ ≤ (4 * S) ^ e := Nat.pow_le_pow_left hEncP e
        _ = 4 ^ e * S ^ e := Nat.mul_pow _ _ _
        _ ≤ 8 ^ D * S ^ D := Nat.mul_le_mul ((Nat.pow_le_pow_left (by decide) e).trans
            (Nat.pow_le_pow_right (by decide) he)) (hSD e he)
        _ ≤ 8 ^ D * (M * S ^ D) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hM1)
    have hpo_enc : (encList encUnary (treePostOrder x)).length ≤ c_po * (4 * S) ^ d_po :=
      (hpo_len p).trans (Nat.mul_le_mul_left c_po (Nat.pow_le_pow_left hEncP d_po))
    have hpo_l : (treePostOrder x).length + 1 ≤ (c_po + 1) * (4 * S) ^ d_po := by
      have h1 := (length_le_length_encList encUnary (treePostOrder x)).trans hpo_enc
      have h2 : 1 ≤ (4 * S) ^ d_po := Nat.one_le_pow _ _ (by omega)
      have hsp : (c_po + 1) * (4 * S) ^ d_po = c_po * (4 * S) ^ d_po + (4 * S) ^ d_po := by ring
      omega
    have hloop : ((treePostOrder x).length + 1) *
        (8 * 2 ^ Dstep * M * S ^ (Dstep + 1) +
          4 * ((encMixedTreeDecompInstance x).length + 1) * M +
          (encP p).length + (encList encUnary (treePostOrder x)).length) ≤
        (c_po + 1) * (8 * 2 ^ Dstep + c_po + 16) * (8 ^ D * (M * S ^ D)) := by
      have h41 : 1 ≤ 4 * S := by omega
      have hinner : 8 * 2 ^ Dstep * M * S ^ (Dstep + 1) +
          4 * ((encMixedTreeDecompInstance x).length + 1) * M +
          (encP p).length + (encList encUnary (treePostOrder x)).length ≤
          (8 * 2 ^ Dstep + c_po + 16) * (M * (4 * S) ^ (max (Dstep + 1) d_po + 1)) := by
        have hA : 8 * 2 ^ Dstep * M * S ^ (Dstep + 1) ≤
            8 * 2 ^ Dstep * (M * (4 * S) ^ (max (Dstep + 1) d_po + 1)) := by
          have hSp : S ^ (Dstep + 1) ≤ (4 * S) ^ (max (Dstep + 1) d_po + 1) :=
            (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right h41 (by omega))
          calc _ = 8 * 2 ^ Dstep * (M * S ^ (Dstep + 1)) := by ring
            _ ≤ 8 * 2 ^ Dstep * (M * (4 * S) ^ (max (Dstep + 1) d_po + 1)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left M hSp)
        have hB : 4 * ((encMixedTreeDecompInstance x).length + 1) * M ≤
            4 * (M * (4 * S) ^ (max (Dstep + 1) d_po + 1)) := by
          have h1 : (encMixedTreeDecompInstance x).length + 1 ≤
              (4 * S) ^ (max (Dstep + 1) d_po + 1) :=
            (by dsimp only [S]; omega : _ ≤ 4 * S).trans (Nat.le_self_pow (by omega) _)
          calc _ = 4 * (M * ((encMixedTreeDecompInstance x).length + 1)) := by ring
            _ ≤ 4 * (M * (4 * S) ^ (max (Dstep + 1) d_po + 1)) :=
                Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left M h1)
        have hC : (encP p).length ≤ 4 * (M * (4 * S) ^ (max (Dstep + 1) d_po + 1)) :=
          (by omega : (encP p).length ≤ 4 * S).trans
            ((Nat.le_self_pow (by omega) _).trans
              ((Nat.le_mul_of_pos_left _ hM1).trans (Nat.le_mul_of_pos_left _ (by decide))))
        have hD : (encList encUnary (treePostOrder x)).length ≤
            c_po * (M * (4 * S) ^ (max (Dstep + 1) d_po + 1)) :=
          hpo_enc.trans (Nat.mul_le_mul_left c_po
            ((Nat.pow_le_pow_right h41 (by omega)).trans (Nat.le_mul_of_pos_left _ hM1)))
        have hsp : (8 * 2 ^ Dstep + c_po + 16) * (M * (4 * S) ^ (max (Dstep + 1) d_po + 1)) =
            8 * 2 ^ Dstep * (M * (4 * S) ^ (max (Dstep + 1) d_po + 1)) +
            c_po * (M * (4 * S) ^ (max (Dstep + 1) d_po + 1)) +
            16 * (M * (4 * S) ^ (max (Dstep + 1) d_po + 1)) := by ring
        omega
      calc _ ≤ ((c_po + 1) * (4 * S) ^ d_po) *
              ((8 * 2 ^ Dstep + c_po + 16) * (M * (4 * S) ^ (max (Dstep + 1) d_po + 1))) :=
            Nat.mul_le_mul hpo_l hinner
        _ = (c_po + 1) * (8 * 2 ^ Dstep + c_po + 16) *
              (M * (4 * S) ^ (d_po + (max (Dstep + 1) d_po + 1))) := by rw [pow_add]; ring
        _ ≤ (c_po + 1) * (8 * 2 ^ Dstep + c_po + 16) * (M * (8 * S) ^ D) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left M
              ((Nat.pow_le_pow_left (by omega) _).trans
                (Nat.pow_le_pow_right (by omega) (by omega))))
        _ = (c_po + 1) * (8 * 2 ^ Dstep + c_po + 16) * (8 ^ D * (M * S ^ D)) := by
            rw [Nat.mul_pow]; ring
    have hD1 := hPpow D1 (by omega)
    have hD2 := hPpow D2 (by omega)
    have hP1 : (encP p).length ≤ 8 ^ D * (M * S ^ D) :=
      (by omega : (encP p).length ≤ (encP p).length + 1).trans (by
        have := hPpow 1 (by omega); simpa using this)
    have hM16 : M ≤ 8 ^ D * (M * S ^ D) :=
      (Nat.le_mul_of_pos_right M (Nat.one_le_pow _ _ hS1)).trans (Nat.le_mul_of_pos_left _ h8D)
    have hRHS : ((c_po + 1) * (8 * 2 ^ Dstep + c_po + 16) + 16) * (8 ^ D * (M * S ^ D)) ≤
        Ctot * (M * S ^ D + 1) := by
      have hcoef : (c_po + 1) * (8 * 2 ^ Dstep + c_po + 16) + 16 ≤
          (c_po + 1) * (8 * 2 ^ Dstep + c_po + 32) := by
        have h1 : 1 ≤ c_po + 1 := Nat.succ_pos _
        nlinarith
      calc _ = ((c_po + 1) * (8 * 2 ^ Dstep + c_po + 16) + 16) * 8 ^ D * (M * S ^ D) := by ring
        _ ≤ ((c_po + 1) * (8 * 2 ^ Dstep + c_po + 32)) * 8 ^ D * (M * S ^ D) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcoef)
        _ ≤ Ctot * (M * S ^ D + 1) := by
            dsimp only [Ctot]
            exact Nat.mul_le_mul (by omega) (Nat.le_succ _)
    have hsp : 16 * (8 ^ D * (M * S ^ D)) +
        (c_po + 1) * (8 * 2 ^ Dstep + c_po + 16) * (8 ^ D * (M * S ^ D)) =
        ((c_po + 1) * (8 * 2 ^ Dstep + c_po + 16) + 16) * (8 ^ D * (M * S ^ D)) := by ring
    dsimp only [id]
    change (encP p).length + ((encP p).length + ((encP p).length + 1) ^ D1) +
        ((encP p).length + ((encP p).length + 1) ^ D2) +
        ((treePostOrder x).length + 1) *
          (8 * 2 ^ Dstep * M * S ^ (Dstep + 1) +
            4 * ((encMixedTreeDecompInstance x).length + 1) * M +
            (encP p).length + (encList encUnary (treePostOrder x)).length) +
        hdTab.length ≤ Ctot * (M * S ^ D + 1)
    omega
  refine ⟨D, (hall.of_enc_eq fun _ ↦ rfl).mono Ctot (fun p ↦ hts p) (fun p ↦ ?_)⟩
  have h1 := hts p
  have hle : 8 * 2 ^ Dstep * (p.2 ^ (p.1.bagWidth + 1) + 1) *
        ((encMixedTreeDecompInstance p.1).length + p.2 + 1) ^ (Dstep + 1) +
      4 * ((encMixedTreeDecompInstance p.1).length + 1) * (p.2 ^ (p.1.bagWidth + 1) + 1) +
      (encP (id p)).length + (encList encUnary (treePostOrder p.1)).length ≤
      ((treePostOrder p.1).length + 1) *
        (8 * 2 ^ Dstep * (p.2 ^ (p.1.bagWidth + 1) + 1) *
            ((encMixedTreeDecompInstance p.1).length + p.2 + 1) ^ (Dstep + 1) +
          4 * ((encMixedTreeDecompInstance p.1).length + 1) * (p.2 ^ (p.1.bagWidth + 1) + 1) +
          (encP (id p)).length + (encList encUnary (treePostOrder p.1)).length) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  dsimp only [Function.comp_def, id] at h1 hle ⊢
  have hfj : ((List.foldl (fun tabs t ↦ dpStep p.1 p.2 tabs t)
      (List.replicate p.1.bags.length []) (treePostOrder p.1)).headD []).length =
      ((List.foldl (dpStep p.1 p.2) (List.replicate p.1.bags.length [])
        (treePostOrder p.1)).headD []).length := rfl
  rw [hfj]
  omega

private theorem computableInPolyTime_dpCappedBudget :
    ComputableInPolyTime dpCappedBudget encMixedTreeDecompInstance encUnary := by
  have hcap : ComputableInPolyTime
      (fun x : MixedTreeDecompInstance ↦ x.graph.vertices.length + 1)
      encMixedTreeDecompInstance encUnary := by
    have hlen : ComputableInPolyTime
        (fun x : MixedTreeDecompInstance ↦ x.graph.vertices.length)
        encMixedTreeDecompInstance encUnary := by fun_prop
    exact ComputableInPolyTime.unary_add' hlen (ComputableInPolyTime.const 1)
  have hbits : ComputableInPolyTime
      (fun x : MixedTreeDecompInstance ↦ (encNat x.k).reverse)
      encMixedTreeDecompInstance encBits :=
    ComputableInPolyTime.bitsReverse.comp
      ((ComputableInPolyTime.of_eq (f := encNat) (encOut := encBits) fun _ ↦ rfl).comp
        (by fun_prop))
  exact (ComputableInPolyTime.bitsBoundedBinaryValueWithInput hcap hbits).of_enc_eq fun x ↦ by
    simp [dpCappedBudget_eq, Cslib.BitString.boundedBinaryValue_eq,
      Cslib.BitString.binaryValue_reverse_bits, encNat_apply]

/-- **Theorem 15** (`\label{thm:tw-algo-coloring}`, `paper.tex:762–766`): given a mixed graph and
a tree decomposition of width `tw`, `k`-`MixedColoring` can be solved in `O^*(k^{\mathrm{tw}})`
time (specifically, `O((x.k ^ x.bagWidth + 1) · (|enc x| + 1) ^ c)` time and space, where
`x.bagWidth ≤ tw` for every valid width-`tw` tree decomposition). -/
theorem thm_tw_algo_coloring :
    ∃ (alg : MixedTreeDecompInstance → Bool) (c : ℕ),
      ComputableInO alg encMixedTreeDecompInstance encBool
        (fun x ↦ (x.k ^ x.bagWidth + 1) * ((encMixedTreeDecompInstance x).length + 1) ^ c)
        (fun x ↦ (x.k ^ x.bagWidth + 1) * ((encMixedTreeDecompInstance x).length + 1) ^ c) ∧
      ∀ (x : MixedTreeDecompInstance) (w : ℕ),
        x.IsValidTreeDecomp w → (alg x = true ↔ x.graph.toMixedGraph.Colorable x.k) := by
  obtain ⟨Drun, hrun⟩ := computableInO_twDPRun
  let encX := encMixedTreeDecompInstance
  have hacyc_poly : ComputableInPolyTime (fun x : MixedTreeDecompInstance ↦ !x.graph.isAcyclicBool)
      encX encBool :=
    ComputableInPolyTime.bool_not.comp
      (MixedGraphInstance.computableInPolyTime_isAcyclicBool.comp (by fun_prop))
  have hcap_poly : ComputableInPolyTime dpCappedBudget encX encUnary :=
    computableInPolyTime_dpCappedBudget
  have hbig_poly : ComputableInPolyTime
      (fun x : MixedTreeDecompInstance ↦
        decide (x.graph.vertices.length ≤ dpCappedBudget x)) encX encBool :=
    ComputableInPolyTime.unary_le' (by fun_prop) hcap_poly
  have hskip_poly : ComputableInPolyTime
      (fun x : MixedTreeDecompInstance ↦
        x.bags.isEmpty || decide (dpCappedBudget x = 0)) encX encBool :=
    ComputableInPolyTime.bool_or' (by fun_prop)
      ((ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.decide_ne hcap_poly (ComputableInPolyTime.const 0))).of_enc_eq
        fun _ ↦ by simp)
  have harg_poly : ComputableInPolyTime
      (fun x : MixedTreeDecompInstance ↦ (x, dpCappedBudget x))
      encX (encPair encX encUnary) :=
    (by fun_prop : ComputableInPolyTime (fun x : MixedTreeDecompInstance ↦ x) encX encX).prod
      hcap_poly
  have hid := ComputableInO.of_eq (f := id) (encIn := encX) (encMid := encX) fun _ ↦ rfl
  obtain ⟨D1, hacycO⟩ := computableInO_comp_poly hacyc_poly hid
  obtain ⟨D2, hbigO⟩ := computableInO_comp_poly hbig_poly hid
  obtain ⟨D3, hskipO⟩ := computableInO_comp_poly hskip_poly hid
  obtain ⟨D4, hargO⟩ := computableInO_comp_poly harg_poly hid
  have hdpO := hrun.comp hargO
  have halgO := hacycO.ite (ComputableInO.const false)
    (hbigO.ite (ComputableInO.const true)
      (hskipO.ite (ComputableInO.const false) hdpO))
  set c := max (max D1 (max D2 D3)) (max D4 (Drun + 2)) + 2
  have hts : ∀ x : MixedTreeDecompInstance,
      (encX x).length + ((encX x).length + 1) ^ D1 +
        (if !x.graph.isAcyclicBool = true then (encX x).length
        else
          (encX x).length + ((encX x).length + 1) ^ D2 +
            (if decide (x.graph.vertices.length ≤ dpCappedBudget x) = true then
              (encX x).length
            else
              (encX x).length + ((encX x).length + 1) ^ D3 +
                (if (x.bags.isEmpty || decide (dpCappedBudget x = 0)) = true then
                  (encX x).length
                else
                  (encX x).length + ((encX x).length + 1) ^ D4 +
                    ((dpCappedBudget x) ^ (x.bagWidth + 1) + 1) *
                      ((encX x).length + dpCappedBudget x + 1) ^ Drun))) ≤
      32 * 3 ^ Drun * ((x.k ^ x.bagWidth + 1) * ((encX x).length + 1) ^ c + 1) := by
    intro x
    set L := (encX x).length + 1
    set K := x.k ^ x.bagWidth + 1
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have hK1 : 1 ≤ K := Nat.succ_pos _
    have hcap_le_k : dpCappedBudget x ≤ x.k := Nat.min_le_right _ _
    have hcap_le_L : dpCappedBudget x ≤ L := by
      have h1 : dpCappedBudget x ≤ x.graph.vertices.length + 1 := Nat.min_le_left _ _
      have h2 := x.length_vertices_le_enc
      dsimp only [L, encX] at *; omega
    have hLc : ∀ e ≤ c, L ^ e ≤ K * L ^ c := fun e he ↦
      (Nat.pow_le_pow_right hL1 he).trans (Nat.le_mul_of_pos_left _ hK1)
    have hD1 := hLc D1 (by omega); have hD2 := hLc D2 (by omega)
    have hD3 := hLc D3 (by omega); have hD4 := hLc D4 (by omega)
    have hL_le := hLc 1 (by omega)
    have h3pos : 1 ≤ 3 ^ Drun := Nat.one_le_pow _ _ (by decide)
    have hKL_3 : K * L ^ c ≤ 3 ^ Drun * (K * L ^ c) := Nat.le_mul_of_pos_left _ h3pos
    have hpow_cap : (dpCappedBudget x) ^ (x.bagWidth + 1) + 1 ≤ L * K := by
      rw [pow_succ']
      have h1 : (dpCappedBudget x) ^ x.bagWidth ≤ x.k ^ x.bagWidth :=
        Nat.pow_le_pow_left hcap_le_k _
      have h2 : dpCappedBudget x * (dpCappedBudget x) ^ x.bagWidth ≤
          L * x.k ^ x.bagWidth := Nat.mul_le_mul hcap_le_L h1
      have h3 : L * x.k ^ x.bagWidth + 1 ≤ L * K := by
        have : L * K = L * x.k ^ x.bagWidth + L := by dsimp only [K]; ring
        omega
      omega
    have hdp_term : ((dpCappedBudget x) ^ (x.bagWidth + 1) + 1) *
        ((encX x).length + dpCappedBudget x + 1) ^ Drun ≤
        3 ^ Drun * (K * L ^ c) := by
      have hbase : (encX x).length + dpCappedBudget x + 1 ≤ 3 * L := by
        dsimp only [L]; omega
      calc _ ≤ (L * K) * (3 * L) ^ Drun :=
            Nat.mul_le_mul hpow_cap (Nat.pow_le_pow_left hbase Drun)
        _ = 3 ^ Drun * (K * (L * L ^ Drun)) := by rw [Nat.mul_pow]; ring
        _ = 3 ^ Drun * (K * L ^ (Drun + 1)) := by rw [← pow_succ']
        _ ≤ 3 ^ Drun * (K * L ^ c) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left K (Nat.pow_le_pow_right hL1 (by omega)))
    have hRHS : 32 * (3 ^ Drun * (K * L ^ c)) ≤ 32 * 3 ^ Drun * (K * L ^ c + 1) := by
      have : 32 * (3 ^ Drun * (K * L ^ c)) = 32 * 3 ^ Drun * (K * L ^ c) := by ring
      rw [this]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    have hL_simp : (encX x).length ≤ K * L ^ c := by
      have : (encX x).length ≤ L := Nat.le_succ _
      have : L ≤ K * L ^ c := by simpa using hL_le
      omega
    split_ifs <;> omega
  exact ⟨twDPAlg, c, (halgO.of_enc_eq fun _ ↦ rfl).mono (32 * 3 ^ Drun) hts hts,
    fun x _ hTD ↦ twDPAlg_eq_true_iff x hTD⟩

/-! ### 4. Joint Non-Vacuity Witness for Theorem 15 -/

/-- Unconditional non-degenerate witness for **Theorem 15**: a 3-vertex mixed graph with edge
`(0, 1)` and arc `(1, 2)` has a valid tree decomposition of width `1` (`bags = [[0, 1], [1, 2]]`),
and is `2`-colorable (with `c(0) = 1, c(1) = 0, c(2) = 1`). -/
theorem thm_tw_algo_coloring_nonvacuity :
    ∃ x : MixedTreeDecompInstance,
      x.graph.vertices.length = 3 ∧
      x.IsValidTreeDecomp 1 ∧
      x.bagWidth = 1 ∧
      x.graph.toMixedGraph.Colorable x.k := by
  let G : MixedGraphInstance := {
    vertices := [0, 1, 2]
    edges := [(0, 1)]
    arcs := [(1, 2)]
  }
  let x : MixedTreeDecompInstance := {
    graph := G
    k := 2
    treeEdges := [(0, 1)]
    bags := [[0, 1], [1, 2]]
  }
  have htree : x.treeGraph.IsTree := by
    refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
    · fin_cases u <;> fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (by
          rw [MixedTreeDecompInstance.treeGraph_adj_iff]; simp [x])
      · exact SimpleGraph.Adj.reachable (by
          rw [MixedTreeDecompInstance.treeGraph_adj_iff]; simp [x])
      · exact SimpleGraph.Reachable.refl _
    · intro u p hp
      cases p with
      | nil => exact hp.ne_nil rfl
      | @cons _ v _ h1 q =>
        cases q with
        | nil => exact h1.ne rfl
        | @cons _ w _ h2 r =>
          have hvu : v ≠ u := h1.ne.symm
          have hwv : w ≠ v := h2.ne.symm
          have hwu : w = u := by fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all
          subst hwu
          have hnd := hp.edges_nodup
          simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd
          exact hnd.1 (Or.inl (Sym2.eq_swap))
  have hTD : x.IsValidTreeDecomp 1 := by
    refine ⟨⟨htree, ?_, ?_, ?_⟩, fun t ↦ ?_⟩
    · ext ⟨v, hv⟩
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      simp only [x, G, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨⟨0, by decide⟩, by rw [MixedTreeDecompInstance.mem_bagSet_iff]; simp [x]⟩
      · exact ⟨⟨0, by decide⟩, by rw [MixedTreeDecompInstance.mem_bagSet_iff]; simp [x]⟩
      · exact ⟨⟨1, by decide⟩, by rw [MixedTreeDecompInstance.mem_bagSet_iff]; simp [x]⟩
    · rintro ⟨u, hu⟩ ⟨v, hv⟩ hadj
      rw [MixedGraph.underlyingGraph_adj] at hadj
      rcases hadj with he | ha | ha
      · rw [MixedGraphInstance.toMixedGraph_edge_iff] at he
        rcases he.2.1 with h | h
        · have ⟨hu0, hv1⟩ : u = 0 ∧ v = 1 := by simpa [x, G] using h
          subst hu0; subst hv1
          exact ⟨⟨0, by decide⟩, by rw [MixedTreeDecompInstance.mem_bagSet_iff]; simp [x],
            by rw [MixedTreeDecompInstance.mem_bagSet_iff]; simp [x]⟩
        · have ⟨hv0, hu1⟩ : v = 0 ∧ u = 1 := by simpa [x, G] using h
          subst hv0; subst hu1
          exact ⟨⟨0, by decide⟩, by rw [MixedTreeDecompInstance.mem_bagSet_iff]; simp [x],
            by rw [MixedTreeDecompInstance.mem_bagSet_iff]; simp [x]⟩
      · rw [MixedGraphInstance.toMixedGraph_arc_iff] at ha
        have ⟨hu1, hv2⟩ : u = 1 ∧ v = 2 := by simpa [x, G] using ha.2
        subst hu1; subst hv2
        exact ⟨⟨1, by decide⟩, by rw [MixedTreeDecompInstance.mem_bagSet_iff]; simp [x],
          by rw [MixedTreeDecompInstance.mem_bagSet_iff]; simp [x]⟩
      · rw [MixedGraphInstance.toMixedGraph_arc_iff] at ha
        have ⟨hv1, hu2⟩ : v = 1 ∧ u = 2 := by simpa [x, G] using ha.2
        subst hv1; subst hu2
        exact ⟨⟨1, by decide⟩, by rw [MixedTreeDecompInstance.mem_bagSet_iff]; simp [x],
          by rw [MixedTreeDecompInstance.mem_bagSet_iff]; simp [x]⟩
    · rintro ⟨v, hv⟩ ⟨a, ha⟩ ⟨b, hb⟩
      fin_cases a <;> fin_cases b
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (by
          rw [SimpleGraph.induce_adj, MixedTreeDecompInstance.treeGraph_adj_iff]; simp [x])
      · exact SimpleGraph.Adj.reachable (by
          rw [SimpleGraph.induce_adj, MixedTreeDecompInstance.treeGraph_adj_iff]; simp [x])
      · exact SimpleGraph.Reachable.refl _
    · refine ⟨Set.toFinite _, ?_⟩
      rw [← x.canonBag_length_eq_ncard t]
      fin_cases t <;> decide
  have hcol : x.graph.toMixedGraph.Colorable x.k := by
    refine ⟨{
      color := fun v ↦ if v.1 = 1 then ⟨0, by decide⟩ else ⟨1, by decide⟩
      valid_edge := fun {u v} he ↦ by
        rw [MixedGraphInstance.toMixedGraph_edge_iff] at he
        rcases he.2.1 with h | h
        · have ⟨h1, h2⟩ : u.1 = 0 ∧ v.1 = 1 := by simpa [x, G] using h
          simp [h1, h2]
        · have ⟨h1, h2⟩ : v.1 = 0 ∧ u.1 = 1 := by simpa [x, G] using h
          simp [h1, h2]
      valid_arc := fun {u v} ha ↦ by
        rw [MixedGraphInstance.toMixedGraph_arc_iff] at ha
        have ⟨h1, h2⟩ : u.1 = 1 ∧ v.1 = 2 := by simpa [x, G] using ha.2
        simp [h1, h2] }⟩
  exact ⟨x, rfl, hTD, by decide, hcol⟩

end Papers.arxiv_2604_15274
