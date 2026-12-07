module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshul Majumdar, "Universal NP-Hardness of
   Clustering under General Utilities", arXiv:2603.00210 (v1), https://arxiv.org/abs/2603.00210.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00210.UniversalHardness

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Case Studies in Clustering Paradigms: DBSCAN and OPTICS Density Extraction

This module formalizes Sections 4.3 and 4.4 of Angshul Majumdar, *"Universal NP-Hardness of
Clustering under General Utilities"* (`arXiv:2603.00210`), under standard Lean axioms:

- **Section 4.3 — DBSCAN Density Connectivity** (`uDens`, `polyTimeVerifiable_uDens`,
  `dbscan_ucp_specialization` for `prop:dbscan:ucp` at `main.tex:746`, `DBSCANUCPDecision`, and
  `dbscanUCPDecision_npComplete` for `thm:dbscan:nphard` at `main.tex:766`).
- **Section 4.4 — OPTICS Variable-Density Extraction** (`opticsScales`, `uOptics`,
  `polyTimeVerifiable_uOptics` for `lem:optics:polyverify` at `main.tex:855`,
  `optics_ucp_specialization` for `prop:optics:ucp` at `main.tex:864`, and
  `opticsUCPDecision_npComplete` for `thm:optics:nphard` at `main.tex:875`).
-/

public section

namespace Papers.arxiv_2603_00210

open Finset PaperLib PaperLib.Statistics.Clustering PaperLib.Computability.Complexity
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private lemma sum_map_range_rat_dens (n : ℕ) (f : ℕ → ℚ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ, List.map_singleton, List.sum_singleton]

private lemma eval_ite_pos {α : Sort*} {P : Prop} {_ : Decidable P} (h : P) {t e : α} :
    ite P t e = t := by split_ifs; rfl

private lemma eval_ite_neg {α : Sort*} {P : Prop} {_ : Decidable P} (h : ¬P) {t e : α} :
    ite P t e = e := by split_ifs; rfl

/-! ### 1. Section 4.3: DBSCAN Density Connectivity as a UCP Instance (`main.tex:706–825`) -/

/-- Fixed density-connectivity utility `U_dens(Π; d)` (`eq:dbscan:U_dens`, `main.tex:736`). -/
@[expose]
noncomputable def uDens (ε : ℚ) (s : ℕ) (δ : ℚ) : PartitionUtilityFamily :=
  fun P d ↦ densityClusterUtility (epsGraph d ε) s δ P

/-- Explicit `Cslib.Complexity.Graph` representing `epsGraph (ucpDist x) ε` on `List.range n`. -/
def epsCsGraph (n : ℕ) (dist : List (List ℚ)) (ε : ℚ) : Graph where
  vertices := List.range n
  edges :=
    ((List.range n).flatMap fun u ↦ (List.range n).map fun v ↦ (u, v)).filter fun p ↦
      decide (p.1 ≠ p.2) &&
        (decide (distEntry dist p.1 p.2 ≤ ε) || decide (distEntry dist p.2 p.1 ≤ ε))

theorem computableInPolyTime_epsCsGraph_comp {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {dist : α → List (List ℚ)} {ε : α → ℚ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hdist : ComputableInPolyTime dist enc (encList (encList encRat)))
    (hε : ComputableInPolyTime ε enc encRat) :
    ComputableInPolyTime (fun x ↦ epsCsGraph (n x) (dist x) (ε x)) enc encGraph := by
  let idUn : α → ℕ → ℕ := fun _ u ↦ u
  have hidUn : ComputableInPolyTime (fun p : α × ℕ ↦ idUn p.1 p.2) (encPair enc encUnary) encNat :=
    unary_to_binary.comp (snd enc encUnary)
  have hverts : ComputableInPolyTime (fun x : α ↦ List.range (n x)) enc (encList encNat) :=
    (mapWithInput (ComputableInPolyTime.range.comp hn) hidUn).of_enc_eq fun _ ↦ by simp [idUn]
  have hpairs : ComputableInPolyTime
      (fun x : α ↦
        (List.range (n x)).flatMap fun u ↦ (List.range (n x)).map fun v ↦ (u, v))
      enc (encList (encPair encUnary encUnary)) :=
    flatMapWithInput (ComputableInPolyTime.range.comp hn)
      (mapWithInput (ComputableInPolyTime.range.comp (hn.comp (fst _ _)))
        (((snd _ _).comp (fst _ _)).prod (snd _ _)))
  have hfilt : ComputableInPolyTime
      (fun x : α ↦
        ((List.range (n x)).flatMap fun u ↦ (List.range (n x)).map fun v ↦ (u, v)).filter fun p ↦
          decide (p.1 ≠ p.2) &&
            (decide (distEntry (dist x) p.1 p.2 ≤ ε x) ||
              decide (distEntry (dist x) p.2 p.1 ≤ ε x)))
      enc (encList (encPair encUnary encUnary)) := by
    refine filterWithInput hpairs ?_
    let E₁ := encPair enc (encPair encUnary encUnary)
    have hx₁ : ComputableInPolyTime (fun r : α × (ℕ × ℕ) ↦ r.1) E₁ enc := fst _ _
    have hu : ComputableInPolyTime (fun r : α × (ℕ × ℕ) ↦ r.2.1) E₁ encUnary :=
      (fst _ _).comp (snd _ _)
    have hv : ComputableInPolyTime (fun r : α × (ℕ × ℕ) ↦ r.2.2) E₁ encUnary :=
      (snd _ _).comp (snd _ _)
    have hne := bool_not.comp (decide_eq' hu hv)
    have hd1 := rat_le' (computableInPolyTime_distEntry_unary (hdist.comp hx₁) hu hv) (hε.comp hx₁)
    have hd2 := rat_le' (computableInPolyTime_distEntry_unary (hdist.comp hx₁) hv hu) (hε.comp hx₁)
    exact bool_and' hne (bool_or' hd1 hd2)
  let idPair : α → (ℕ × ℕ) → (ℕ × ℕ) := fun _ p ↦ p
  have hidPair : ComputableInPolyTime
      (fun r : α × (ℕ × ℕ) ↦ idPair r.1 r.2)
      (encPair enc (encPair encUnary encUnary)) (encPair encNat encNat) :=
    (unary_to_binary.comp
      ((fst encUnary encUnary).comp (snd enc (encPair encUnary encUnary)))).prod
      (unary_to_binary.comp
        ((snd encUnary encUnary).comp (snd enc (encPair encUnary encUnary))))
  have hedges : ComputableInPolyTime
      (fun x : α ↦ (epsCsGraph (n x) (dist x) (ε x)).edges)
      enc (encList (encPair encNat encNat)) :=
    (mapWithInput hfilt hidPair).of_enc_eq fun _ ↦ by simp [idPair, epsCsGraph]
  unfold epsCsGraph
  exact encGraph_mk_polyTime hverts hedges

private lemma epsCsGraph_toSimpleGraph_adj {n : ℕ} (dist : List (List ℚ)) (ε : ℚ)
    {u v : ℕ} (hu : u < n) (hv : v < n) :
    (epsCsGraph n dist ε).toSimpleGraph.Adj u v ↔
      (epsGraph (fun i j : Fin n ↦ distEntry dist i.1 j.1) ε).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  rw [Graph.toSimpleGraph_adj, epsGraph_adj_iff]
  simp only [ne_eq, Fin.ext_iff]
  constructor
  · rintro ⟨hne, hmem⟩
    have hpair : ∀ {a b : ℕ}, (a, b) ∈ (epsCsGraph n dist ε).edges →
        distEntry dist a b ≤ ε ∨ distEntry dist b a ≤ ε := by
      intro a b hab
      dsimp [epsCsGraph] at hab
      have hb := (List.mem_filter.mp hab).2
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hb
      exact hb.2
    rcases hmem with h1 | h2
    · exact ⟨hne, hpair h1⟩
    · exact ⟨hne, (hpair h2).symm⟩
  · rintro ⟨hne, hd⟩
    refine ⟨hne, Or.inl ?_⟩
    dsimp [epsCsGraph]
    rw [List.mem_filter]
    refine ⟨List.mem_flatMap.mpr ⟨u, List.mem_range.mpr hu,
      List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩⟩, ?_⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨hne, hd⟩

private lemma inducedEdgeCount_eq_inducedEdgesCount {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    inducedEdgeCount G S = inducedEdgesCount G S := by
  rw [inducedEdgeCount_eq_card_filter, inducedEdgesCount_eq_card_filter]

private lemma inducedEdgeCount_eq_ordered_sum {V : Type*} [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :
    inducedEdgeCount G C =
      ∑ u ∈ C, ∑ v ∈ C, if u < v ∧ G.Adj u v then 1 else 0 := by
  rw [inducedEdgeCount_eq_card_lt, card_eq_sum_ones, sum_filter, sum_product]

private def densEdgesClusterCode (dist : List (List ℚ)) (assign : List ℕ) (ε : ℚ)
    (n a : ℕ) : ℚ :=
  ((List.range n).map fun u ↦
    ((List.range n).map fun v ↦
      if decide (u < v) && decide (assign.getD u 0 = a) && decide (assign.getD v 0 = a) &&
          (decide (distEntry dist u v ≤ ε) || decide (distEntry dist v u ≤ ε))
        then (1 : ℚ) else 0).sum).sum

private theorem computableInPolyTime_densEdgesClusterCode_comp {α : Type} {enc : α ↪ List Bool}
    {dist : α → List (List ℚ)} {assign : α → List ℕ} {ε : α → ℚ} {n a : α → ℕ}
    (hdist : ComputableInPolyTime dist enc (encList (encList encRat)))
    (hasg : ComputableInPolyTime assign enc (encList encNat))
    (hε : ComputableInPolyTime ε enc encRat)
    (hn : ComputableInPolyTime n enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime
      (fun x ↦ densEdgesClusterCode (dist x) (assign x) (ε x) (n x) (a x)) enc encRat := by
  unfold densEdgesClusterCode
  refine computableInPolyTime_rat_listSum' (mapWithInput (ComputableInPolyTime.range.comp hn) ?_)
  refine computableInPolyTime_rat_listSum'
    (mapWithInput (ComputableInPolyTime.range.comp (hn.comp (fst _ _))) ?_)
  let E₂ := encPair (encPair enc encUnary) encUnary
  have hx₀ : ComputableInPolyTime (fun s : (α × ℕ) × ℕ ↦ s.1.1) E₂ enc :=
    (fst _ _).comp (fst _ _)
  have hu : ComputableInPolyTime (fun s : (α × ℕ) × ℕ ↦ s.1.2) E₂ encUnary :=
    (snd _ _).comp (fst _ _)
  have hv : ComputableInPolyTime (fun s : (α × ℕ) × ℕ ↦ s.2) E₂ encUnary := snd _ _
  have hlt := binary_lt' (unary_to_binary.comp hu) (unary_to_binary.comp hv)
  have hua := decide_eq'
    (listGetDWithInput (hasg.comp hx₀) hu 0) (unary_to_binary.comp (ha.comp hx₀))
  have hva := decide_eq'
    (listGetDWithInput (hasg.comp hx₀) hv 0) (unary_to_binary.comp (ha.comp hx₀))
  have hd1 := rat_le' (computableInPolyTime_distEntry_unary (hdist.comp hx₀) hu hv) (hε.comp hx₀)
  have hd2 := rat_le' (computableInPolyTime_distEntry_unary (hdist.comp hx₀) hv hu) (hε.comp hx₀)
  exact ite' (bool_and' (bool_and' (bool_and' hlt hua) hva) (bool_or' hd1 hd2))
    (const 1) (const 0)

private def uDensEvalGeneral (n : ℕ) (dist : List (List ℚ)) (k : ℕ) (assign : List ℕ)
    (ε : ℚ) (s : ℕ) (δ : ℚ) : ℚ :=
  let G := epsCsGraph n dist ε
  if ((List.range n).filter fun a ↦ decide (a < k)).any fun a ↦
      let cl := (List.range n).filter fun i ↦ decide (assign.getD i 0 = a)
      decide (cl.length = s) &&
      graphConnectedBool G cl &&
      decide (δ ≤ (2 * densEdgesClusterCode dist assign ε n a) / (cl.length : ℚ))
    then (s : ℚ)
    else - ((n : ℚ) * (n : ℚ))

private theorem computableInPolyTime_uDensEvalGeneral_comp {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {dist : α → List (List ℚ)} {k : α → ℕ} {assign : α → List ℕ}
    {ε : α → ℚ} {s : α → ℕ} {δ : α → ℚ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hdist : ComputableInPolyTime dist enc (encList (encList encRat)))
    (hk : ComputableInPolyTime k enc encNat)
    (hasg : ComputableInPolyTime assign enc (encList encNat))
    (hε : ComputableInPolyTime ε enc encRat)
    (hs : ComputableInPolyTime s enc encNat)
    (hδ : ComputableInPolyTime δ enc encRat) :
    ComputableInPolyTime
      (fun x ↦ uDensEvalGeneral (n x) (dist x) (k x) (assign x) (ε x) (s x) (δ x))
      enc encRat := by
  have hn_bin := unary_to_binary.comp hn
  have hG := computableInPolyTime_epsCsGraph_comp hn hdist hε
  have hclusters : ComputableInPolyTime
      (fun x : α ↦ (List.range (n x)).filter fun a ↦ decide (a < k x))
      enc (encList encUnary) :=
    filterWithInput (ComputableInPolyTime.range.comp hn)
      (binary_lt' (unary_to_binary.comp (snd _ _)) (hk.comp (fst _ _)))
  have hany : ComputableInPolyTime
      (fun x : α ↦
        ((List.range (n x)).filter fun a ↦ decide (a < k x)).any fun a ↦
          let cl := (List.range (n x)).filter fun i ↦ decide ((assign x).getD i 0 = a)
          decide (cl.length = s x) &&
          graphConnectedBool (epsCsGraph (n x) (dist x) (ε x)) cl &&
          decide (δ x ≤
            (2 * densEdgesClusterCode (dist x) (assign x) (ε x) (n x) a) / (cl.length : ℚ)))
      enc encBool := by
    refine anyWithInput hclusters ?_
    let E₁ := encPair enc encUnary
    have hx₁ : ComputableInPolyTime (fun q : α × ℕ ↦ q.1) E₁ enc := fst _ _
    have ha₁ : ComputableInPolyTime (fun q : α × ℕ ↦ q.2) E₁ encUnary := snd _ _
    have hcl : ComputableInPolyTime
        (fun q : α × ℕ ↦ (List.range (n q.1)).filter fun i ↦ decide ((assign q.1).getD i 0 = q.2))
        E₁ (encList encUnary) :=
      filterWithInput (ComputableInPolyTime.range.comp (hn.comp hx₁))
        (decide_eq'
          (listGetDWithInput (hasg.comp (hx₁.comp (fst _ _))) (snd _ _) 0)
          (unary_to_binary.comp (ha₁.comp (fst _ _))))
    let idCl : (α × ℕ) → ℕ → ℕ := fun _ u ↦ u
    have hidCl : ComputableInPolyTime (fun p : (α × ℕ) × ℕ ↦ idCl p.1 p.2)
        (encPair E₁ encUnary) encNat :=
      unary_to_binary.comp (snd E₁ encUnary)
    have hcl_nat : ComputableInPolyTime
        (fun q : α × ℕ ↦ (List.range (n q.1)).filter fun i ↦ decide ((assign q.1).getD i 0 = q.2))
        E₁ (encList encNat) :=
      (mapWithInput hcl hidCl).of_enc_eq fun _ ↦ by simp [idCl]
    have hcl_len := unary_to_binary.comp ((length_list encUnary).comp hcl)
    have hchk1 := decide_eq' hcl_len (hs.comp hx₁)
    have hchk2 := computableInPolyTime_graphConnectedBool.comp ((hG.comp hx₁).prod hcl_nat)
    have hedg := computableInPolyTime_densEdgesClusterCode_comp
      (hdist.comp hx₁) (hasg.comp hx₁) (hε.comp hx₁) (hn.comp hx₁) ha₁
    have hchk3 := rat_le' (hδ.comp hx₁)
      (rat_div' (rat_mul' (const 2) hedg) (rat_natCast.comp hcl_len))
    exact bool_and' (bool_and' hchk1 hchk2) hchk3
  unfold uDensEvalGeneral
  dsimp only
  exact ite' hany (rat_natCast.comp hs)
    (rat_neg' (rat_mul' (rat_natCast.comp hn_bin) (rat_natCast.comp hn_bin)))

private lemma uDensEvalGeneral_eq (x : UCPInput) (assign : List ℕ)
    (h : IsValidKAssign x.n x.k assign) (ε : ℚ) (s : ℕ) (δ : ℚ) :
    uDensEvalGeneral x.n x.dist x.k assign ε s δ =
      uDens ε s δ (partitionOfAssign h) (ucpDist x) := by
  set P := partitionOfAssign h
  let clusterOf (a : ℕ) : Finset (Fin x.n) := univ.filter fun i : Fin x.n ↦ assign.getD i.1 0 = a
  let clList (a : ℕ) : List ℕ := (List.range x.n).filter fun i ↦ decide (assign.getD i 0 = a)
  have hcl_len : ∀ a : ℕ, (clList a).length = (clusterOf a).card := by
    intro a
    have hrange_fin : List.range x.n = (List.finRange x.n).map Fin.val :=
      List.ext_getElem (by simp) fun i _ _ ↦ by simp
    have heq_cl : clList a =
        ((List.finRange x.n).filter fun i : Fin x.n ↦ decide (assign.getD i.1 0 = a)).map
          Fin.val := by
      dsimp [clList]
      rw [hrange_fin, List.filter_map]
      rfl
    rw [heq_cl, List.length_map]
    have hnd : ((List.finRange x.n).filter fun i : Fin x.n ↦
        decide (assign.getD i.1 0 = a)).Nodup := (List.nodup_finRange x.n).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext i
    simp [clusterOf]
  have hconn_iff : ∀ a : ℕ,
      graphConnectedBool (epsCsGraph x.n x.dist ε) (clList a) = true ↔
        ((epsGraph (ucpDist x) ε).induce (clusterOf a : Set (Fin x.n))).Connected := by
    intro a
    rw [graphConnectedBool_eq_true_iff]
    let iso : (epsCsGraph x.n x.dist ε).toSimpleGraph.induce {v | v ∈ clList a} ≃g
        (epsGraph (ucpDist x) ε).induce (clusterOf a : Set (Fin x.n)) :=
      { toFun := fun v ↦
          have hv : v.1 ∈ clList a := v.2
          have hlt : v.1 < x.n := List.mem_range.mp (List.mem_filter.mp hv).1
          have heq : assign.getD v.1 0 = a := of_decide_eq_true (List.mem_filter.mp hv).2
          ⟨⟨v.1, hlt⟩, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, heq⟩)⟩
        invFun := fun i ↦
          ⟨i.1.1, List.mem_filter.mpr
            ⟨List.mem_range.mpr i.1.2, decide_eq_true (mem_filter.mp i.2).2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := @fun u v ↦ by
          have hu_lt : u.1 < x.n := List.mem_range.mp (List.mem_filter.mp u.2).1
          have hv_lt : v.1 < x.n := List.mem_range.mp (List.mem_filter.mp v.2).1
          exact (epsCsGraph_toSimpleGraph_adj x.dist ε hu_lt hv_lt).symm }
    exact iso.connected_iff
  have hedg_eq : ∀ a : ℕ,
      densEdgesClusterCode x.dist assign ε x.n a =
        (inducedEdgeCount (epsGraph (ucpDist x) ε) (clusterOf a) : ℚ) := by
    intro a
    classical
    unfold densEdgesClusterCode
    rw [sum_map_range_rat_dens, ← Fin.sum_univ_eq_sum_range]
    rw [inducedEdgeCount_eq_ordered_sum (epsGraph (ucpDist x) ε) (clusterOf a), Nat.cast_sum]
    have dinner : ∀ u : Fin x.n,
        ((List.range x.n).map fun v ↦
          if decide (u.1 < v) && decide (assign.getD u.1 0 = a) &&
              decide (assign.getD v 0 = a) &&
              (decide (distEntry x.dist u.1 v ≤ ε) || decide (distEntry x.dist v u.1 ≤ ε))
            then (1 : ℚ) else 0).sum =
        if u ∈ clusterOf a then
          ∑ v ∈ clusterOf a,
            if u < v ∧ (epsGraph (ucpDist x) ε).Adj u v then (1 : ℚ) else 0
        else 0 := by
      intro u
      rw [sum_map_range_rat_dens, ← Fin.sum_univ_eq_sum_range]
      by_cases hu : u ∈ clusterOf a
      · rw [eval_ite_pos hu]
        have hua : assign.getD u.1 0 = a := (mem_filter.mp hu).2
        rw [sum_filter]
        refine sum_congr rfl fun v _ ↦ ?_
        by_cases hv : assign.getD v.1 0 = a
        · rw [eval_ite_pos hv]
          by_cases hcond : u < v ∧ (epsGraph (ucpDist x) ε).Adj u v
          · have hd : distEntry x.dist u.1 v.1 ≤ ε ∨ distEntry x.dist v.1 u.1 ≤ ε :=
              (epsGraph_adj_iff (ucpDist x) ε u v).mp hcond.2 |>.2
            have hb : (decide (u.1 < v.1) && decide (assign.getD u.1 0 = a) &&
                decide (assign.getD v.1 0 = a) &&
                (decide (distEntry x.dist u.1 v.1 ≤ ε) ||
                  decide (distEntry x.dist v.1 u.1 ≤ ε))) = true := by
              simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
              exact ⟨⟨⟨hcond.1, hua⟩, hv⟩, hd⟩
            rw [hb, eval_ite_pos rfl, eval_ite_pos hcond]
          · have hb : (decide (u.1 < v.1) && decide (assign.getD u.1 0 = a) &&
                decide (assign.getD v.1 0 = a) &&
                (decide (distEntry x.dist u.1 v.1 ≤ ε) ||
                  decide (distEntry x.dist v.1 u.1 ≤ ε))) = false := by
              rw [Bool.eq_false_iff]; intro ht
              simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ht
              exact hcond ⟨ht.1.1.1,
                (epsGraph_adj_iff (ucpDist x) ε u v).mpr ⟨Fin.ne_of_lt ht.1.1.1, ht.2⟩⟩
            rw [hb, eval_ite_neg Bool.false_ne_true, eval_ite_neg hcond]
        · rw [eval_ite_neg hv]
          have hb : (decide (u.1 < v.1) && decide (assign.getD u.1 0 = a) &&
              decide (assign.getD v.1 0 = a) &&
              (decide (distEntry x.dist u.1 v.1 ≤ ε) ||
                decide (distEntry x.dist v.1 u.1 ≤ ε))) = false := by
            rw [Bool.eq_false_iff]; intro ht
            simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
            exact hv ht.1.2
          rw [hb, eval_ite_neg Bool.false_ne_true]
      · rw [eval_ite_neg hu]
        have hua : assign.getD u.1 0 ≠ a := fun ha' ↦ hu (mem_filter.mpr ⟨mem_univ _, ha'⟩)
        refine sum_eq_zero fun v _ ↦ ?_
        have hb : (decide (u.1 < v.1) && decide (assign.getD u.1 0 = a) &&
            decide (assign.getD v.1 0 = a) &&
            (decide (distEntry x.dist u.1 v.1 ≤ ε) ||
              decide (distEntry x.dist v.1 u.1 ≤ ε))) = false := by
          rw [Bool.eq_false_iff]; intro ht
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
          exact hua ht.1.1.2
        rw [hb, eval_ite_neg Bool.false_ne_true]
    rw [sum_congr rfl fun u _ ↦ dinner u, ← sum_filter]
    have hfilt_eq : (univ.filter fun u : Fin x.n ↦ u ∈ clusterOf a) = clusterOf a :=
      filter_univ_mem (clusterOf a)
    rw [hfilt_eq]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [Nat.cast_sum]
    refine sum_congr rfl fun v _ ↦ ?_
    by_cases hc : u < v ∧ (epsGraph (ucpDist x) ε).Adj u v
    · rw [eval_ite_pos hc, eval_ite_pos hc, Nat.cast_one]
    · rw [eval_ite_neg hc, eval_ite_neg hc, Nat.cast_zero]
  unfold uDensEvalGeneral uDens
  dsimp only
  have hany_iff :
      (((List.range x.n).filter fun a ↦ decide (a < x.k)).any fun a ↦
        decide ((clList a).length = s) &&
        graphConnectedBool (epsCsGraph x.n x.dist ε) (clList a) &&
        decide (δ ≤ (2 * densEdgesClusterCode x.dist assign ε x.n a) / ((clList a).length : ℚ))) =
        true ↔
      ∃ C ∈ P.parts, C.card = s ∧
        ((epsGraph (ucpDist x) ε).induce (C : Set (Fin x.n))).Connected ∧
        δ ≤ avgDegreeDensity (epsGraph (ucpDist x) ε) C := by
    simp only [List.any_eq_true, List.mem_filter, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨a, ⟨_, ha_lt⟩, ⟨hlen, hconn⟩, hdens⟩
      rw [hcl_len a] at hlen hdens
      rw [hconn_iff a] at hconn
      rw [hedg_eq a] at hdens
      refine ⟨clusterOf a, ?_, hlen, hconn, ?_⟩
      · simp only [P, partitionOfAssign_parts]
        exact mem_image.mpr ⟨a, mem_range.mpr ha_lt, rfl⟩
      · rw [avgDegreeDensity_eq_div]
        exact hdens
    · rintro ⟨C, hCP, hCs, hconn, hdens⟩
      simp only [P, partitionOfAssign_parts] at hCP
      obtain ⟨a, ha_range, rfl⟩ := mem_image.mp hCP
      have ha_lt : a < x.k := mem_range.mp ha_range
      refine ⟨a, ⟨ha_lt.trans_le h.2.1, ha_lt⟩, ⟨?_, ?_⟩, ?_⟩
      · rwa [hcl_len a]
      · exact (hconn_iff a).mpr hconn
      · rw [hcl_len a, hedg_eq a]
        rwa [avgDegreeDensity_eq_div] at hdens
  by_cases hex : ∃ C ∈ P.parts, C.card = s ∧
      ((epsGraph (ucpDist x) ε).induce (C : Set (Fin x.n))).Connected ∧
      δ ≤ avgDegreeDensity (epsGraph (ucpDist x) ε) C
  · rw [hany_iff.mpr hex, eval_ite_pos rfl, densityClusterUtility_of_exists _ _ _ _ hex]
  · have hany_f : (((List.range x.n).filter fun a ↦ decide (a < x.k)).any fun a ↦
        decide ((clList a).length = s) &&
        graphConnectedBool (epsCsGraph x.n x.dist ε) (clList a) &&
        decide (δ ≤ (2 * densEdgesClusterCode x.dist assign ε x.n a) / ((clList a).length : ℚ))) =
        false :=
      Bool.eq_false_iff.mpr fun ht ↦ hex (hany_iff.mp ht)
    rw [hany_f, eval_ite_neg Bool.false_ne_true, densityClusterUtility_of_not_exists _ _ _ _ hex,
      Fintype.card_fin]
    ring

/-- `uDens ε s δ` satisfies Assumption 3.2 (`PolyTimeVerifiable`, `main.tex:744`). -/
theorem polyTimeVerifiable_uDens (ε : ℚ) (s : ℕ) (δ : ℚ) :
    PolyTimeVerifiable (uDens ε s δ) := by
  let E := encPair encUCPInput (encList encNat)
  have hx : ComputableInPolyTime (fun p : UCPInput × List ℕ ↦ p.1) E encUCPInput := fst _ _
  have hn := encUCPInput_n_polyTime hx
  have hdist := encUCPInput_dist_polyTime hx
  have hk := encUCPInput_k_polyTime hx
  have hasg : ComputableInPolyTime (fun p : UCPInput × List ℕ ↦ p.2) E (encList encNat) := snd _ _
  refine ⟨fun p ↦ uDensEvalGeneral p.1.n p.1.dist p.1.k p.2 ε s δ,
    computableInPolyTime_uDensEvalGeneral_comp hn hdist hk hasg (const ε) (const s) (const δ),
    fun x assign h ↦ uDensEvalGeneral_eq x assign h ε s δ⟩

/-- **Proposition 4.5 (`prop:dbscan:ucp`, `main.tex:746`) — UCP Specialization for DBSCAN
Density-Connected Clustering**: `uDens ε s δ` satisfies Assumption 3.2, so maximizing `uDens` over
`2`-partitions (`k = 2`) is an instance of `optUCP` with `UCPDecision (uDens ε s δ) ∈ NP`. -/
theorem dbscan_ucp_specialization (ε : ℚ) (s : ℕ) (δ : ℚ) :
    PolyTimeVerifiable (uDens ε s δ) ∧
    UCPDecision (uDens ε s δ) ∈ NP encUCPInput :=
  ⟨polyTimeVerifiable_uDens ε s δ, ucpDecision_mem_NP (polyTimeVerifiable_uDens ε s δ)⟩

/-- Encoded instance `(ucp, s, delta)` of the DBSCAN density-connectivity UCP-Decision problem
constructed in Theorem 4.7 (`thm:dbscan:nphard`, `main.tex:766–789`). -/
@[ext]
structure DBSCANUCPInput where
  /-- Underlying `UCPInput` (`k = 2`). -/
  ucp : UCPInput
  /-- Target cluster size `s`. -/
  s : ℕ
  /-- Target average-degree density threshold `δ`. -/
  delta : ℚ
  deriving DecidableEq, Repr

/-- Encoding of `DBSCANUCPInput`. -/
enc_structure encDBSCANUCPInput : DBSCANUCPInput where
  ucp : encUCPInput,
  s : encNat,
  delta : encRat

attribute [local fun_prop] encDBSCANUCPInput_ucp_polyTime encDBSCANUCPInput_s_polyTime
  encDBSCANUCPInput_delta_polyTime encDBSCANUCPInput_mk_polyTime

/-- **DBSCAN UCP-Decision (`DBSCANUCPDecision`, `main.tex:766–789`)**: decide whether a `2`-way
metric clustering instance `z.ucp` admits a `2`-partition `Π` attaining
`uDens 1 z.s z.delta Π (ucpDist z.ucp) ≥ z.ucp.threshold`. -/
@[expose]
def DBSCANUCPDecision : Set DBSCANUCPInput :=
  {z | z.ucp.k = 2 ∧ z.ucp ∈ UCPDecision (uDens 1 z.s z.delta)}

private noncomputable def dbscanWitnessPoly : Polynomial ℕ :=
  Polynomial.X * (2 * Polynomial.X + 1) + 5

/-- `DBSCANUCPDecision` belongs to `NP`. -/
theorem dbscanUCPDecision_mem_NP : DBSCANUCPDecision ∈ NP encDBSCANUCPInput := by
  let E := encPair encDBSCANUCPInput (encList encNat)
  let check (p : DBSCANUCPInput × List ℕ) : Bool :=
    decide (p.1.ucp.k = 2) &&
    isMetricMatrixBool p.1.ucp.n p.1.ucp.dist &&
    isValidKAssignBool p.1.ucp.n p.1.ucp.k p.2 &&
    decide (p.1.ucp.threshold ≤
      uDensEvalGeneral p.1.ucp.n p.1.ucp.dist p.1.ucp.k p.2 1 p.1.s p.1.delta)
  have hz : ComputableInPolyTime (fun p : DBSCANUCPInput × List ℕ ↦ p.1) E encDBSCANUCPInput :=
    fst _ _
  have hucp := encDBSCANUCPInput_ucp_polyTime hz
  have hn := encUCPInput_n_polyTime hucp
  have hdist := encUCPInput_dist_polyTime hucp
  have hk := encUCPInput_k_polyTime hucp
  have hT := encUCPInput_threshold_polyTime hucp
  have hs := encDBSCANUCPInput_s_polyTime hz
  have hδ := encDBSCANUCPInput_delta_polyTime hz
  have hasg : ComputableInPolyTime (fun p : DBSCANUCPInput × List ℕ ↦ p.2) E (encList encNat) :=
    snd _ _
  have heval := computableInPolyTime_uDensEvalGeneral_comp hn hdist hk hasg (const 1) hs hδ
  have hcheck : ComputableInPolyTime check E encBool :=
    bool_and'
      (bool_and'
        (bool_and' (decide_eq' hk (const 2))
          (computableInPolyTime_isMetricMatrixBool.comp (hn.prod hdist)))
        (computableInPolyTime_isValidKAssignBool.comp ((hn.prod hk).prod hasg)))
      (rat_le' hT heval)
  refine mem_NP_of_check (p := dbscanWitnessPoly) (.list .nat) hcheck ?_ ?_
  · intro z assign hchk
    dsimp only [check] at hchk
    simp only [Bool.and_eq_true, isMetricMatrixBool_eq_true_iff,
      isValidKAssignBool_eq_true_iff, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hk2, hmet⟩, hval⟩, hge⟩
    rw [uDensEvalGeneral_eq z.ucp assign hval 1 z.s z.delta] at hge
    exact ⟨hk2, hmet, hval.1, hval.2.1, partitionOfAssign hval,
      partitionOfAssign_mem_kPartitions hval, hge⟩
  · rintro z ⟨hk2, hmet, hk1, hkle, P, hPk, hge⟩
    obtain ⟨assign, hval, hPeq⟩ := exists_assign_of_mem_kPartitions hk1 hPk
    refine ⟨assign, ?_, ?_⟩
    · dsimp only [check]
      simp only [Bool.and_eq_true, isMetricMatrixBool_eq_true_iff,
        isValidKAssignBool_eq_true_iff, decide_eq_true_eq]
      rw [uDensEvalGeneral_eq z.ucp assign hval 1 z.s z.delta, hPeq]
      exact ⟨⟨⟨hk2, hmet⟩, hval⟩, hge⟩
    · set L := (encDBSCANUCPInput z).length
      have hnL : z.ucp.n ≤ L := by
        have h1 : z.ucp.n ≤ (encUCPInput z.ucp).length := by
          simpa only [encUnary_apply, List.length_replicate] using encUCPInput_n_length_le z.ucp
        exact h1.trans (encDBSCANUCPInput_ucp_length_le z)
      have hpoly : dbscanWitnessPoly.eval L = L * (2 * L + 1) + 5 := by simp [dbscanWitnessPoly]
      rw [hpoly]
      have h1 : (encList encNat assign).length ≤ assign.length * (2 * L + 1) := by
        refine length_encList_le encNat assign (b := L) fun v hv ↦ ?_
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hv
        have hlt_n : idx < z.ucp.n := hval.2.2.1 ▸ hidx
        have hgetD : assign.getD idx 0 = assign[idx] := List.getD_eq_getElem assign 0 hidx
        have hv_lt : assign[idx] < z.ucp.n := (hgetD ▸ hval.2.2.2.1 idx hlt_n).trans_le hkle
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact Nat.size_le.mpr (hv_lt.trans_le (hnL.trans Nat.lt_two_pow_self.le))
      rw [hval.2.2.1] at h1
      nlinarith

private def yesDBSCAN : DBSCANUCPInput :=
  ⟨⟨2, [[0, 1], [1, 0]], 2, 1⟩, 1, 0⟩

private def noDBSCAN : DBSCANUCPInput :=
  ⟨⟨2, [[0, 2], [2, 0]], 2, 1⟩, 1, 2⟩

private lemma isMetricMatrix_two_const_dens (c : ℚ) (hc : 1 ≤ c ∧ c ≤ 2) :
    IsMetricMatrix 2 [[0, c], [c, 0]] := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j l ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp <;> linarith
  · fin_cases i <;> fin_cases j <;> simp <;> linarith
  · fin_cases i <;> fin_cases j <;> simp
  · fin_cases i <;> fin_cases j <;> fin_cases l <;> simp <;> linarith

private lemma twoPointSingletonPartition_dens :
    ∃ P ∈ kPartitions (Fin 2) 2, (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) ∧
      ({0} : Finset (Fin 2)) ∈ P.parts := by
  have hvalid : IsValidKAssign 2 2 [0, 1] := by
    refine ⟨by decide, by decide, by decide, fun i hi ↦ ?_, fun a ha ↦ ?_⟩
    · interval_cases i <;> simp
    · interval_cases a
      · exact ⟨0, by decide, by simp⟩
      · exact ⟨1, by decide, by simp⟩
  let P := partitionOfAssign hvalid
  refine ⟨P, partitionOfAssign_mem_kPartitions hvalid, mem_singleton_self 0, ?_⟩
  simp only [P, partitionOfAssign_parts]
  refine mem_image.mpr ⟨0, mem_range.mpr (by decide), ?_⟩
  ext i
  fin_cases i <;> simp

private lemma yesDBSCAN_mem : yesDBSCAN ∈ DBSCANUCPDecision := by
  change yesDBSCAN.ucp.k = 2 ∧ yesDBSCAN.ucp ∈ UCPDecision (uDens 1 yesDBSCAN.s yesDBSCAN.delta)
  dsimp only [yesDBSCAN]
  rw [mem_ucpDecision_iff]
  obtain ⟨P, hPk, _, h0P⟩ := twoPointSingletonPartition_dens
  refine ⟨rfl, isMetricMatrix_two_const_dens 1 ⟨le_rfl, by norm_num⟩,
    by decide, by decide, P, hPk, ?_⟩
  unfold uDens
  have hex : ∃ C ∈ P.parts, C.card = 1 ∧
      ((epsGraph (ucpDist ⟨2, [[0, 1], [1, 0]], 2, 1⟩) 1).induce
        (C : Set (Fin 2))).Connected ∧
      (0 : ℚ) ≤ avgDegreeDensity (epsGraph (ucpDist ⟨2, [[0, 1], [1, 0]], 2, 1⟩) 1) C := by
    refine ⟨{0}, h0P, card_singleton 0, ?_, ?_⟩
    · rw [SimpleGraph.connected_iff]
      refine ⟨fun u v ↦ ?_, ⟨⟨0, mem_singleton_self 0⟩⟩⟩
      have huv : u = v := Subtype.ext (by
        have hu := mem_singleton.mp u.2
        have hv := mem_singleton.mp v.2
        rw [hu, hv])
      subst huv
      exact SimpleGraph.Reachable.refl u
    · rw [avgDegreeDensity_eq_div]
      positivity
  rw [densityClusterUtility_of_exists _ _ _ _ hex]
  norm_num

private lemma noDBSCAN_notMem : noDBSCAN ∉ DBSCANUCPDecision := by
  change ¬(noDBSCAN.ucp.k = 2 ∧ noDBSCAN.ucp ∈ UCPDecision (uDens 1 noDBSCAN.s noDBSCAN.delta))
  dsimp only [noDBSCAN]
  rw [mem_ucpDecision_iff]
  rintro ⟨_, _, _, _, P, _, hge⟩
  unfold uDens at hge
  by_cases hex : ∃ C ∈ P.parts, C.card = 1 ∧
      ((epsGraph (ucpDist ⟨2, [[0, 2], [2, 0]], 2, 1⟩) 1).induce
        (C : Set (Fin 2))).Connected ∧
      (2 : ℚ) ≤ avgDegreeDensity (epsGraph (ucpDist ⟨2, [[0, 2], [2, 0]], 2, 1⟩) 1) C
  · rcases hex with ⟨C, _, hC1, _, hdens⟩
    obtain ⟨x₀, rfl⟩ := card_eq_one.mp hC1
    have hedg0 : inducedEdgeCount (epsGraph (ucpDist ⟨2, [[0, 2], [2, 0]], 2, 1⟩) 1) {x₀} = 0 := by
      classical
      rw [inducedEdgeCount_eq_ordered_sum]
      simp
    rw [avgDegreeDensity_eq_div, hedg0, card_singleton] at hdens
    norm_num at hdens
  · rw [densityClusterUtility_of_not_exists _ _ _ _ hex, Fintype.card_fin] at hge
    norm_num at hge

private def graphAllEdgesTwice (G : Graph) : ℕ :=
  let V := distinctNatList G.vertices
  ((V.flatMap fun u ↦ V.map fun v ↦ (u, v)).filter fun p ↦ G.adjBool p.1 p.2).length

private theorem computableInPolyTime_graphAllEdgesTwice :
    ComputableInPolyTime graphAllEdgesTwice encGraph encUnary := by
  have hverts : ComputableInPolyTime Graph.vertices encGraph (encList encNat) := by fun_prop
  have hV := computableInPolyTime_distinctNatList.comp hverts
  unfold graphAllEdgesTwice
  dsimp only
  refine (length_list (encPair encNat encNat)).comp (filterWithInput ?_ ?_)
  · exact flatMapWithInput hV
      (mapWithInput (hV.comp (fst _ _)) (((snd _ _).comp (fst _ _)).prod (snd _ _)))
  · exact Graph.computableInPolyTime_adjBool_comp (fst _ _)
      ((fst _ _).comp (snd _ _)) ((snd _ _).comp (snd _ _))

private lemma graphAllEdgesTwice_eq (G : Graph) :
    graphAllEdgesTwice G = 2 * inducedEdgesCount G.induced univ := by
  classical
  set V := distinctNatList G.vertices
  unfold graphAllEdgesTwice
  dsimp only
  have hnd : (V.flatMap fun u ↦ V.map fun v ↦ (u, v)).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun u _ ↦ (nodup_distinctNatList G.vertices).map
      fun a b h ↦ (Prod.mk.inj h).2, ?_⟩
    refine (nodup_distinctNatList G.vertices).pairwise_of_forall_ne fun u _ v _ huv p hp1 hp2 ↦ ?_
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp1
    obtain ⟨b, _, hEq⟩ := List.mem_map.mp hp2
    exact huv (Prod.mk.inj hEq).1.symm
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  let S_lt : Finset ({v // v ∈ G.vertices} × {v // v ∈ G.vertices}) :=
    (univ ×ˢ univ).filter fun q ↦ q.1.1 < q.2.1 ∧ G.induced.Adj q.1 q.2
  have hind_eq : inducedEdgesCount G.induced univ = S_lt.card := by
    rw [inducedEdgesCount_eq_card_filter]
    refine (Finset.card_bij
      (fun q _ ↦ ({q.1, q.2} : Finset {v // v ∈ G.vertices}))
      (fun q hq ↦ by
        rcases mem_filter.mp hq with ⟨_, _, hadj⟩
        simpa only [mem_filter] using
          (⟨mem_powersetCard.mpr ⟨subset_univ _, card_pair hadj.ne⟩,
            q.1, mem_insert_self q.1 {q.2}, q.2,
            mem_insert_of_mem (mem_singleton_self q.2), hadj⟩ :
            ({q.1, q.2} : Finset _) ∈ (univ : Finset _).powersetCard 2 ∧
              ∃ u ∈ ({q.1, q.2} : Finset _), ∃ v ∈ ({q.1, q.2} : Finset _), G.induced.Adj u v))
      (fun q₁ hq₁ q₂ hq₂ hEq ↦ by
        have hlt₁ : q₁.1.1 < q₁.2.1 := (mem_filter.mp hq₁).2.1
        have hlt₂ : q₂.1.1 < q₂.2.1 := (mem_filter.mp hq₂).2.1
        have hm₁ : q₁.1 ∈ ({q₂.1, q₂.2} : Finset _) := hEq ▸ mem_insert_self q₁.1 {q₁.2}
        have hm₂ : q₁.2 ∈ ({q₂.1, q₂.2} : Finset _) :=
          hEq ▸ mem_insert_of_mem (mem_singleton_self q₁.2)
        rcases mem_insert.mp hm₁ with h1 | h1 <;> rcases mem_insert.mp hm₂ with h2 | h2
        · have v1 := congrArg Subtype.val h1
          have v2 := congrArg Subtype.val h2
          omega
        · exact Prod.ext h1 (mem_singleton.mp h2)
        · have v1 := congrArg Subtype.val (mem_singleton.mp h1)
          have v2 := congrArg Subtype.val h2
          omega
        · have v1 := congrArg Subtype.val (mem_singleton.mp h1)
          have v2 := congrArg Subtype.val (mem_singleton.mp h2)
          omega)
      (fun e he ↦ by
        have he' : e ∈ (univ : Finset _).powersetCard 2 ∧ ∃ u ∈ e, ∃ v ∈ e, G.induced.Adj u v := by
          simpa only [mem_filter] using he
        rcases he' with ⟨he2, u, hue, v, hve, hadj⟩
        have hp : ({u, v} : Finset _) = e :=
          eq_of_subset_of_card_le
            (insert_subset_iff.mpr ⟨hue, singleton_subset_iff.mpr hve⟩)
            (by rw [(mem_powersetCard.mp he2).2, card_pair hadj.ne])
        have hne_val : u.1 ≠ v.1 := fun h ↦ hadj.ne (Subtype.ext h)
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · exact ⟨(u, v), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hlt, hadj⟩, hp⟩
        · exact ⟨(v, u),
            mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hgt, hadj.symm⟩,
            (Finset.pair_comm v u).trans hp⟩)).symm
  rw [hind_eq]
  let S_gt : Finset ({v // v ∈ G.vertices} × {v // v ∈ G.vertices}) :=
    (univ ×ˢ univ).filter fun q ↦ q.2.1 < q.1.1 ∧ G.induced.Adj q.1 q.2
  have hgt_card : S_gt.card = S_lt.card :=
    Finset.card_bij (fun q _ ↦ (q.2, q.1))
      (fun q hq ↦ by
        rcases mem_filter.mp hq with ⟨_, hlt, hadj⟩
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hlt, hadj.symm⟩)
      (fun q₁ _ q₂ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      (fun q hq ↦ ⟨(q.2, q.1), by
        rcases mem_filter.mp hq with ⟨_, hlt, hadj⟩
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hlt, hadj.symm⟩, rfl⟩)
  have hdisj : Disjoint S_lt S_gt :=
    Finset.disjoint_left.mpr fun q h1 h2 ↦ by
      have l1 := (mem_filter.mp h1).2.1
      have l2 := (mem_filter.mp h2).2.1
      omega
  have hbij : (((V.flatMap fun u ↦ V.map fun v ↦ (u, v)).filter
      fun p ↦ G.adjBool p.1 p.2).toFinset).card = (S_lt ∪ S_gt).card := by
    refine Finset.card_bij
      (fun p hp ↦
        have hp' := List.mem_filter.mp (List.mem_toFinset.mp hp)
        have hmem := List.mem_flatMap.mp hp'.1
        have huV : p.1 ∈ G.vertices := by
          rcases hmem with ⟨u, hu, hm⟩
          rcases List.mem_map.mp hm with ⟨v, _, hEq⟩
          exact mem_distinctNatList.mp ((Prod.mk.inj hEq).1 ▸ hu)
        have hvV : p.2 ∈ G.vertices := by
          rcases hmem with ⟨u, _, hm⟩
          rcases List.mem_map.mp hm with ⟨v, hv, hEq⟩
          exact mem_distinctNatList.mp ((Prod.mk.inj hEq).2 ▸ hv)
        (⟨p.1, huV⟩, ⟨p.2, hvV⟩))
      (fun p hp ↦ by
        have hp' := List.mem_filter.mp (List.mem_toFinset.mp hp)
        have hadj : G.toSimpleGraph.Adj p.1 p.2 := (Graph.adjBool_eq_true_iff _ _ _).mp hp'.2
        rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
            hlt, hadj⟩)
        · exact (hadj.ne heq).elim
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
            hgt, hadj⟩))
      (fun p₁ _ p₂ _ h ↦ Prod.ext (congrArg Subtype.val (Prod.mk.inj h).1)
        (congrArg Subtype.val (Prod.mk.inj h).2))
      (fun q hq ↦ by
        have hadj : G.induced.Adj q.1 q.2 := by
          rcases mem_union.mp hq with h1 | h2
          · exact (mem_filter.mp h1).2.2
          · exact (mem_filter.mp h2).2.2
        refine ⟨(q.1.1, q.2.1), ?_, Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)⟩
        rw [List.mem_toFinset, List.mem_filter, Graph.adjBool_eq_true_iff]
        refine ⟨List.mem_flatMap.mpr ⟨q.1.1, mem_distinctNatList.mpr q.1.2,
          List.mem_map.mpr ⟨q.2.1, mem_distinctNatList.mpr q.2.2, rfl⟩⟩, hadj⟩)
  rw [hbij, card_union_of_disjoint hdisj, hgt_card, Nat.two_mul]

/-- Polynomial-time reduction from `FixedDensityConnectedSubgraph` (`FDCS`) to `DBSCANUCPDecision`
(`main.tex:772–790`). -/
def fromFDCSToDBSCAN (x : FDCSInstance) : DBSCANUCPInput :=
  let V := distinctNatList x.graph.vertices
  let n := V.length
  if decide (x.size = 0) || decide (n < x.size) then noDBSCAN
  else if decide (x.size = n) then
    if graphConnectedBool x.graph V && decide (2 * x.minEdges ≤ graphAllEdgesTwice x.graph)
      then yesDBSCAN else noDBSCAN
  else
    ⟨⟨n, graphMetricMatrix x.graph, 2, (x.size : ℚ)⟩,
     x.size, (2 * (x.minEdges : ℚ)) / (x.size : ℚ)⟩

theorem computableInPolyTime_fromFDCSToDBSCAN :
    ComputableInPolyTime fromFDCSToDBSCAN encFDCS encDBSCANUCPInput := by
  have hG : ComputableInPolyTime FDCSInstance.graph encFDCS encGraph := by fun_prop
  have hverts : ComputableInPolyTime Graph.vertices encGraph (encList encNat) := by fun_prop
  have hV := computableInPolyTime_distinctNatList.comp (hverts.comp hG)
  have hn := (length_list encNat).comp hV
  have hn_bin := unary_to_binary.comp hn
  have hs : ComputableInPolyTime FDCSInstance.size encFDCS encNat := by fun_prop
  have hτ : ComputableInPolyTime FDCSInstance.minEdges encFDCS encNat := by fun_prop
  have hconn := computableInPolyTime_graphConnectedBool.comp (hG.prod hV)
  have hedg := unary_to_binary.comp (computableInPolyTime_graphAllEdgesTwice.comp hG)
  have hucp := encUCPInput_mk_polyTime hn
    (computableInPolyTime_graphMetricMatrix.comp hG) (const 2) (rat_natCast.comp hs)
  have hδ := rat_div' (rat_mul' (const 2) (rat_natCast.comp hτ)) (rat_natCast.comp hs)
  unfold fromFDCSToDBSCAN
  dsimp only
  exact ite' (bool_or' (decide_eq' hs (const 0)) (binary_lt' hn_bin hs))
    (const noDBSCAN)
    (ite' (decide_eq' hs hn_bin)
      (ite' (bool_and' hconn (binary_le' (binary_mul' (const 2) hτ) hedg))
        (const yesDBSCAN) (const noDBSCAN))
      (encDBSCANUCPInput_mk_polyTime hucp hs hδ))

theorem fromFDCSToDBSCAN_mem_iff (x : FDCSInstance) :
    x ∈ FixedDensityConnectedSubgraph ↔ fromFDCSToDBSCAN x ∈ DBSCANUCPDecision := by
  unfold fromFDCSToDBSCAN
  dsimp only
  set V := distinctNatList x.graph.vertices
  set n := V.length
  have hcard_V : Fintype.card {v // v ∈ x.graph.vertices} = n :=
    Fintype.card_congr (graphVertexEquiv x.graph).symm |>.trans (Fintype.card_fin n)
  by_cases hbad : x.size = 0 ∨ n < x.size
  · have hbad_b : (decide (x.size = 0) || decide (n < x.size)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hbad
    simp only [hbad_b, ↓reduceIte]
    refine ⟨fun ⟨S, hScard, hconn, _⟩ ↦ ?_, fun h ↦ (noDBSCAN_notMem h).elim⟩
    rcases hbad with hs0 | hlt
    · obtain ⟨⟨u, huS⟩⟩ := hconn.nonempty
      have hpos : 0 < S.card := card_pos.mpr ⟨u, huS⟩
      omega
    · have hle : S.card ≤ n := (card_le_univ S).trans_eq hcard_V
      omega
  · have hbad_f : (decide (x.size = 0) || decide (n < x.size)) = false := by
      rw [Bool.eq_false_iff]; intro ht
      simp only [Bool.or_eq_true, decide_eq_true_eq] at ht
      exact hbad ht
    simp only [hbad_f, Bool.false_eq_true, ↓reduceIte]
    push Not at hbad
    have hs1 : 1 ≤ x.size := Nat.pos_of_ne_zero hbad.1
    by_cases hsn : x.size = n
    · simp only [decide_eq_true hsn, ↓reduceIte]
      have hconn_univ :
          graphConnectedBool x.graph V = true ↔
            (x.graph.induced.induce
              ((univ : Finset {v // v ∈ x.graph.vertices}) : Set _)).Connected := by
        rw [graphConnectedBool_eq_true_iff]
        let iso : x.graph.toSimpleGraph.induce {v | v ∈ V} ≃g
            x.graph.induced.induce ((univ : Finset {v // v ∈ x.graph.vertices}) : Set _) :=
          { toFun := fun u ↦ ⟨⟨u.1, mem_distinctNatList.mp u.2⟩, mem_coe.mpr (mem_univ _)⟩
            invFun := fun u ↦ ⟨u.1.1, mem_distinctNatList.mpr u.1.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := Iff.rfl }
        exact iso.connected_iff
      by_cases hchk :
          (graphConnectedBool x.graph V &&
            decide (2 * x.minEdges ≤ graphAllEdgesTwice x.graph)) = true
      · simp only [hchk, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq, hconn_univ,
          graphAllEdgesTwice_eq] at hchk
        refine ⟨fun _ ↦ yesDBSCAN_mem, fun _ ↦ ⟨univ, ?_, hchk.1, by omega⟩⟩
        rw [card_univ, hcard_V, hsn]
      · have hchk_f :
            (graphConnectedBool x.graph V &&
              decide (2 * x.minEdges ≤ graphAllEdgesTwice x.graph)) = false :=
          Bool.eq_false_iff.mpr hchk
        simp only [hchk_f, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun ⟨S, hScard, hconn, hedg⟩ ↦ ?_, fun h ↦ (noDBSCAN_notMem h).elim⟩
        exfalso
        have hSuniv : S = univ := eq_univ_of_card S (by rw [hScard, hsn, hcard_V])
        subst hSuniv
        apply hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq, hconn_univ, graphAllEdgesTwice_eq]
        exact ⟨hconn, by omega⟩
    · simp only [decide_eq_false hsn, Bool.false_eq_true, ↓reduceIte]
      have hslt : x.size < n := lt_of_le_of_ne hbad.2 hsn
      have hn2 : 2 ≤ n := by omega
      let ucp₀ : UCPInput := ⟨n, graphMetricMatrix x.graph, 2, (x.size : ℚ)⟩
      let δ₀ : ℚ := (2 * (x.minEdges : ℚ)) / (x.size : ℚ)
      have hs_pos_q : (0 : ℚ) < (x.size : ℚ) := Nat.cast_pos.mpr hs1
      let Gfin : SimpleGraph (Fin n) :=
        SimpleGraph.comap (graphVertexEquiv x.graph) x.graph.induced
      have hd_eq : ucpDist ucp₀ = graphDist (R := ℚ) Gfin := by
        funext i j
        dsimp only [ucp₀]
        rw [ucpDist_eq_distEntry, distEntry_graphMetricMatrix, graphDist_eq_ite, graphDist_eq_ite]
        by_cases hij : i = j
        · subst hij; simp
        · have heq_v : graphVertexEquiv x.graph i ≠ graphVertexEquiv x.graph j :=
            (graphVertexEquiv x.graph).injective.ne hij
          simp only [hij, heq_v, reduceIte]
          split_ifs with h1 h2 <;> simp_all [Gfin]
      have heps_eq : epsGraph (ucpDist ucp₀) 1 = Gfin := by
        rw [hd_eq]
        exact epsGraph_graphDist_one Gfin
      have hedg_map : ∀ C : Finset (Fin n),
          inducedEdgeCount Gfin C =
            inducedEdgesCount x.graph.induced (C.map (graphVertexEquiv x.graph).toEmbedding) := by
        intro C
        rw [inducedEdgeCount_eq_inducedEdgesCount, inducedEdgesCount_eq_card_filter,
          inducedEdgesCount_eq_card_filter]
        refine Finset.card_bij
          (fun e _ ↦ e.map (graphVertexEquiv x.graph).toEmbedding)
          (fun e he ↦ by
            have he' : e ∈ C.powersetCard 2 ∧ ∃ u ∈ e, ∃ v ∈ e, Gfin.Adj u v := by
              simpa only [mem_filter] using he
            rcases he' with ⟨he2, u, hue, v, hve, hadj⟩
            rcases mem_powersetCard.mp he2 with ⟨heC, hcard2⟩
            simpa only [mem_filter] using
              (⟨mem_powersetCard.mpr ⟨map_subset_map.mpr heC, (card_map _).trans hcard2⟩,
                graphVertexEquiv x.graph u, mem_map_of_mem _ hue,
                graphVertexEquiv x.graph v, mem_map_of_mem _ hve, hadj⟩ :
                e.map (graphVertexEquiv x.graph).toEmbedding ∈
                  (C.map (graphVertexEquiv x.graph).toEmbedding).powersetCard 2 ∧
                  ∃ u ∈ e.map (graphVertexEquiv x.graph).toEmbedding,
                    ∃ v ∈ e.map (graphVertexEquiv x.graph).toEmbedding,
                      x.graph.induced.Adj u v))
          (fun e₁ _ e₂ _ hEq ↦ by
            ext i
            exact ⟨fun hi ↦ by
              have hm : graphVertexEquiv x.graph i ∈
                  e₂.map (graphVertexEquiv x.graph).toEmbedding := by
                rw [← hEq]; exact mem_map_of_mem _ hi
              simpa using hm,
              fun hi ↦ by
                have hm : graphVertexEquiv x.graph i ∈
                    e₁.map (graphVertexEquiv x.graph).toEmbedding := by
                  rw [hEq]; exact mem_map_of_mem _ hi
                simpa using hm⟩)
          (fun f hf ↦ by
            have hf' : f ∈ (C.map (graphVertexEquiv x.graph).toEmbedding).powersetCard 2 ∧
                ∃ u ∈ f, ∃ v ∈ f, x.graph.induced.Adj u v := by
              simpa only [mem_filter] using hf
            rcases hf' with ⟨hf2, u, huf, v, hvf, hadj⟩
            rcases mem_powersetCard.mp hf2 with ⟨hfS, hcard2⟩
            refine ⟨f.map (graphVertexEquiv x.graph).symm.toEmbedding, ?_, ?_⟩
            · have hsub_C : f.map (graphVertexEquiv x.graph).symm.toEmbedding ⊆ C := by
                intro i hi
                obtain ⟨w, hw, rfl⟩ := mem_map.mp hi
                obtain ⟨j, hj, hEq⟩ := mem_map.mp (hfS hw)
                have : (graphVertexEquiv x.graph).symm w = j := by
                  rw [← hEq]; exact (graphVertexEquiv x.graph).symm_apply_apply j
                exact this ▸ hj
              have hadj' : Gfin.Adj ((graphVertexEquiv x.graph).symm u)
                  ((graphVertexEquiv x.graph).symm v) := by
                change x.graph.induced.Adj
                  (graphVertexEquiv x.graph ((graphVertexEquiv x.graph).symm u))
                  (graphVertexEquiv x.graph ((graphVertexEquiv x.graph).symm v))
                simpa using hadj
              simpa only [mem_filter] using
                (⟨mem_powersetCard.mpr ⟨hsub_C, (card_map _).trans hcard2⟩,
                  (graphVertexEquiv x.graph).symm u, mem_map_of_mem _ huf,
                  (graphVertexEquiv x.graph).symm v, mem_map_of_mem _ hvf, hadj'⟩ :
                  f.map (graphVertexEquiv x.graph).symm.toEmbedding ∈ C.powersetCard 2 ∧
                    ∃ u' ∈ f.map (graphVertexEquiv x.graph).symm.toEmbedding,
                      ∃ v' ∈ f.map (graphVertexEquiv x.graph).symm.toEmbedding, Gfin.Adj u' v')
            · ext w
              constructor
              · intro hw
                obtain ⟨i, hi, hw_eq⟩ := mem_map.mp hw
                obtain ⟨y, hy, hi_eq⟩ := mem_map.mp hi
                have hwy : w = y := by
                  rw [← hw_eq]
                  change graphVertexEquiv x.graph i = y
                  rw [← hi_eq]
                  exact (graphVertexEquiv x.graph).apply_symm_apply y
                exact hwy ▸ hy
              · intro hw
                exact mem_map.mpr ⟨(graphVertexEquiv x.graph).symm w, mem_map_of_mem _ hw,
                  (graphVertexEquiv x.graph).apply_symm_apply w⟩)
      change x ∈ FixedDensityConnectedSubgraph ↔
        (ucp₀.k = 2 ∧ ucp₀ ∈ UCPDecision (uDens 1 x.size δ₀))
      rw [mem_ucpDecision_iff]
      constructor
      · rintro ⟨S, hScard, hconn, hedg⟩
        let C₁ : Finset (Fin n) := S.map (graphVertexEquiv x.graph).symm.toEmbedding
        let C₂ : Finset (Fin n) := C₁ᶜ
        have hC₁_card : C₁.card = x.size := (card_map _).trans hScard
        have hC₂_card : C₂.card = n - x.size := by
          dsimp [C₂]
          rw [card_compl, Fintype.card_fin, hC₁_card]
        have hC₁_ne : C₁.Nonempty := card_pos.mp (by omega)
        have hC₂_ne : C₂.Nonempty := card_pos.mp (by omega)
        have hC₁2_ne : C₁ ≠ C₂ := fun hEq ↦ by
          have hm : hC₁_ne.choose ∈ C₂ := hEq ▸ hC₁_ne.choose_spec
          exact (mem_compl.mp hm) hC₁_ne.choose_spec
        let P : Finpartition (univ : Finset (Fin n)) :=
          { parts := {C₁, C₂}
            supIndep := by
              apply Set.PairwiseDisjoint.supIndep
              intro A hA B hB hAB
              simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
                at hA hB
              rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
              · exact (hAB rfl).elim
              · exact disjoint_compl_right
              · exact disjoint_compl_left
              · exact (hAB rfl).elim
            sup_parts := by simp [C₂]
            bot_notMem := by
              simp only [bot_eq_empty, mem_insert, mem_singleton, not_or]
              exact ⟨hC₁_ne.ne_empty.symm, hC₂_ne.ne_empty.symm⟩ }
        have hPk : P ∈ kPartitions (Fin n) 2 :=
          mem_kPartitions_iff.mpr (card_pair hC₁2_ne)
        refine ⟨rfl, isMetricMatrix_graphMetricMatrix x.graph, Nat.le_add_left 1 1, hn2,
          P, hPk, ?_⟩
        change (x.size : ℚ) ≤ uDens 1 x.size δ₀ P (ucpDist ucp₀)
        unfold uDens
        rw [heps_eq]
        have hconn_C₁ : (Gfin.induce (C₁ : Set (Fin n))).Connected := by
          let iso : x.graph.induced.induce (S : Set _) ≃g Gfin.induce (C₁ : Set (Fin n)) :=
            { toFun := fun u ↦ ⟨(graphVertexEquiv x.graph).symm u.1,
                mem_coe.mpr (mem_map_of_mem _ u.2)⟩
              invFun := fun i ↦ ⟨graphVertexEquiv x.graph i.1, by
                obtain ⟨w, hw, hEq⟩ := mem_map.mp i.2
                have hw' : graphVertexEquiv x.graph i.1 = w := by
                  rw [← hEq]; exact (graphVertexEquiv x.graph).apply_symm_apply w
                exact hw' ▸ hw⟩
              left_inv := fun u ↦ Subtype.ext ((graphVertexEquiv x.graph).apply_symm_apply u.1)
              right_inv := fun i ↦ Subtype.ext ((graphVertexEquiv x.graph).symm_apply_apply i.1)
              map_rel_iff' := @fun u v ↦ by
                change Gfin.Adj ((graphVertexEquiv x.graph).symm u.1)
                    ((graphVertexEquiv x.graph).symm v.1) ↔ x.graph.induced.Adj u.1 v.1
                simp [Gfin] }
          exact iso.connected_iff.mp hconn
        have hmap_S : C₁.map (graphVertexEquiv x.graph).toEmbedding = S := by
          ext w
          constructor
          · intro hw
            obtain ⟨i, hi, hw_eq⟩ := mem_map.mp hw
            obtain ⟨u, hu, hi_eq⟩ := mem_map.mp hi
            have hwu : w = u := by
              rw [← hw_eq]
              change graphVertexEquiv x.graph i = u
              rw [← hi_eq]
              exact (graphVertexEquiv x.graph).apply_symm_apply u
            exact hwu ▸ hu
          · intro hw
            exact mem_map.mpr ⟨(graphVertexEquiv x.graph).symm w, mem_map_of_mem _ hw,
              (graphVertexEquiv x.graph).apply_symm_apply w⟩
        have hedg_C₁ : inducedEdgeCount Gfin C₁ = inducedEdgesCount x.graph.induced S := by
          rw [hedg_map C₁, hmap_S]
        have hdens_C₁ : δ₀ ≤ avgDegreeDensity Gfin C₁ := by
          rw [avgDegreeDensity_eq_div, hedg_C₁, hC₁_card]
          dsimp [δ₀]
          exact div_le_div_of_nonneg_right
            (by exact_mod_cast Nat.mul_le_mul_left 2 hedg) hs_pos_q.le
        have hex : ∃ C ∈ P.parts, C.card = x.size ∧ (Gfin.induce (C : Set (Fin n))).Connected ∧
            δ₀ ≤ avgDegreeDensity Gfin C :=
          ⟨C₁, mem_insert_self C₁ {C₂}, hC₁_card, hconn_C₁, hdens_C₁⟩
        rw [densityClusterUtility_of_exists _ _ _ _ hex]
      · rintro ⟨_, _, _, _, P, _, hge⟩
        change (x.size : ℚ) ≤ uDens 1 x.size δ₀ P (ucpDist ucp₀) at hge
        unfold uDens at hge
        rw [heps_eq] at hge
        have hex : ∃ C ∈ P.parts, C.card = x.size ∧ (Gfin.induce (C : Set (Fin n))).Connected ∧
            δ₀ ≤ avgDegreeDensity Gfin C := by
          by_contra hnot
          rw [densityClusterUtility_of_not_exists _ _ _ _ hnot, Fintype.card_fin] at hge
          have hnn : (0 : ℚ) ≤ (n : ℚ) ^ 2 := sq_nonneg _
          linarith
        rcases hex with ⟨C, _, hCcard, hconn, hdens⟩
        let S : Finset {v // v ∈ x.graph.vertices} :=
          C.map (graphVertexEquiv x.graph).toEmbedding
        have hScard : S.card = x.size := (card_map _).trans hCcard
        have hconn_S : (x.graph.induced.induce (S : Set _)).Connected := by
          let iso : Gfin.induce (C : Set (Fin n)) ≃g x.graph.induced.induce (S : Set _) :=
            { toFun := fun i ↦ ⟨graphVertexEquiv x.graph i.1, mem_coe.mpr (mem_map_of_mem _ i.2)⟩
              invFun := fun u ↦ ⟨(graphVertexEquiv x.graph).symm u.1, by
                obtain ⟨j, hj, hEq⟩ := mem_map.mp u.2
                have : (graphVertexEquiv x.graph).symm u.1 = j := by
                  rw [← hEq]; exact (graphVertexEquiv x.graph).symm_apply_apply j
                exact this ▸ hj⟩
              left_inv := fun i ↦ Subtype.ext ((graphVertexEquiv x.graph).symm_apply_apply i.1)
              right_inv := fun u ↦ Subtype.ext ((graphVertexEquiv x.graph).apply_symm_apply u.1)
              map_rel_iff' := Iff.rfl }
          exact iso.connected_iff.mp hconn
        dsimp [δ₀] at hdens
        rw [avgDegreeDensity_eq_div, hedg_map C, hCcard, div_le_div_iff_of_pos_right hs_pos_q]
          at hdens
        have h2le : 2 * x.minEdges ≤ 2 * inducedEdgesCount x.graph.induced S := by
          exact_mod_cast hdens
        exact ⟨S, hScard, hconn_S, by omega⟩

/-- `FixedDensityConnectedSubgraph` reduces in polynomial time to `DBSCANUCPDecision`. -/
theorem polyTimeReducible_FDCS_DBSCANUCPDecision :
    PolyTimeReducible encFDCS encDBSCANUCPInput FixedDensityConnectedSubgraph DBSCANUCPDecision :=
  ⟨fromFDCSToDBSCAN, computableInPolyTime_fromFDCSToDBSCAN, fromFDCSToDBSCAN_mem_iff⟩

/-- **Theorem 4.7 (`thm:dbscan:nphard`, `main.tex:766`) — NP-Hardness and NP-Completeness of
DBSCAN Density-Based Optimality**: `DBSCANUCPDecision` is `NP`-hard and `NP`-complete. -/
theorem dbscanUCPDecision_npHard : NPHard encDBSCANUCPInput DBSCANUCPDecision :=
  FixedDensityConnectedSubgraph_npHard.trans polyTimeReducible_FDCS_DBSCANUCPDecision

theorem dbscanUCPDecision_npComplete : NPComplete encDBSCANUCPInput DBSCANUCPDecision :=
  ⟨dbscanUCPDecision_mem_NP, dbscanUCPDecision_npHard⟩

/-! ### 2. Section 4.4: OPTICS Variable-Density Extraction (`main.tex:827–909`) -/

/-- Candidate neighborhood scale set `ℰ(d, ε_max) = {d(i, j) : d(i, j) ≤ ε_max} ∪ {ε_max}`
(`main.tex:840`). -/
@[expose]
def opticsScales {V : Type*} [Fintype V] (d : V → V → ℚ) (ε_max : ℚ) : Finset ℚ :=
  insert ε_max (((univ ×ˢ univ).image fun p : V × V ↦ d p.1 p.2).filter fun r ↦ r ≤ ε_max)

/-- Fixed OPTICS multi-scale extraction utility `U_opt(Π; d) = max_{ε ∈ ℰ(d, ε_max)} U_dens^{(ε)}`
(`eq:optics:U_optics`, `main.tex:848`). -/
@[expose]
noncomputable def uOptics (ε_max : ℚ) (s : ℕ) (τ : ℕ) : PartitionUtilityFamily :=
  fun P d ↦ (opticsScales d ε_max).sup' (insert_nonempty _ _) fun ε ↦
    densityClusterUtility (epsGraph d ε) s ((2 * (τ : ℚ)) / (s : ℚ)) P

/-- Scale-monotonicity collapse of `uOptics` to `uDens` at `ε_max` (`main.tex:890–895`). -/
theorem uOptics_eq_uDens (ε_max : ℚ) (s : ℕ) (τ : ℕ) {n : ℕ}
    (P : Finpartition (univ : Finset (Fin n))) (d : Fin n → Fin n → ℚ) :
    uOptics ε_max s τ P d = uDens ε_max s ((2 * (τ : ℚ)) / (s : ℚ)) P d := by
  unfold uOptics uDens
  refine sup_opticsScales_densityClusterUtility_eq d (mem_insert_self _ _) (fun ε hε ↦ ?_) s _ P
  rcases mem_insert.mp hε with rfl | hfilt
  · exact le_rfl
  · exact (mem_filter.mp hfilt).2

/-- **Lemma 4.8 (`lem:optics:polyverify`, `main.tex:855`) — Polynomial-Time Verifiability of
`uOptics`**: `uOptics ε_max s τ` satisfies Assumption 3.2. -/
theorem polyTimeVerifiable_uOptics (ε_max : ℚ) (s : ℕ) (τ : ℕ) :
    PolyTimeVerifiable (uOptics ε_max s τ) := by
  obtain ⟨evalCode, hpoly, hspec⟩ := polyTimeVerifiable_uDens ε_max s ((2 * (τ : ℚ)) / (s : ℚ))
  exact ⟨evalCode, hpoly, fun x assign h ↦
    (hspec x assign h).trans (uOptics_eq_uDens ε_max s τ (partitionOfAssign h) (ucpDist x)).symm⟩

/-- **Proposition 4.9 (`prop:optics:ucp`, `main.tex:864`) — UCP Specialization for OPTICS
Extraction**: `uOptics` satisfies Assumption 3.2 and `UCPDecision (uOptics ε_max s τ) ∈ NP`. -/
theorem optics_ucp_specialization (ε_max : ℚ) (s : ℕ) (τ : ℕ) :
    PolyTimeVerifiable (uOptics ε_max s τ) ∧
    UCPDecision (uOptics ε_max s τ) ∈ NP encUCPInput :=
  ⟨polyTimeVerifiable_uOptics ε_max s τ, ucpDecision_mem_NP (polyTimeVerifiable_uOptics ε_max s τ)⟩

/-- Encoded instance `(ucp, s, tau)` of the OPTICS multi-scale UCP-Decision problem
(`thm:optics:nphard`, `main.tex:875–904`). -/
@[ext]
structure OPTICSUCPInput where
  /-- Underlying `UCPInput` (`k = 2`). -/
  ucp : UCPInput
  /-- Target cluster size `s`. -/
  s : ℕ
  /-- Target minimum induced edge count `τ`. -/
  tau : ℕ
  deriving DecidableEq, Repr

/-- Encoding of `OPTICSUCPInput`. -/
enc_structure encOPTICSUCPInput : OPTICSUCPInput where
  ucp : encUCPInput,
  s : encNat,
  tau : encNat

attribute [local fun_prop] encOPTICSUCPInput_ucp_polyTime encOPTICSUCPInput_s_polyTime
  encOPTICSUCPInput_tau_polyTime encOPTICSUCPInput_mk_polyTime

/-- **OPTICS Multi-Scale UCP-Decision (`OPTICSUCPDecision`, `main.tex:875`)**. -/
@[expose]
def OPTICSUCPDecision : Set OPTICSUCPInput :=
  {z | z.ucp.k = 2 ∧ z.ucp ∈ UCPDecision (uOptics 1 z.s z.tau)}

private def opticsToDBSCAN (z : OPTICSUCPInput) : DBSCANUCPInput :=
  ⟨z.ucp, z.s, (2 * (z.tau : ℚ)) / (z.s : ℚ)⟩

private theorem computableInPolyTime_opticsToDBSCAN :
    ComputableInPolyTime opticsToDBSCAN encOPTICSUCPInput encDBSCANUCPInput := by
  have hucp : ComputableInPolyTime OPTICSUCPInput.ucp encOPTICSUCPInput encUCPInput := by fun_prop
  have hs : ComputableInPolyTime OPTICSUCPInput.s encOPTICSUCPInput encNat := by fun_prop
  have hτ : ComputableInPolyTime OPTICSUCPInput.tau encOPTICSUCPInput encNat := by fun_prop
  unfold opticsToDBSCAN
  exact encDBSCANUCPInput_mk_polyTime hucp hs
    (rat_div' (rat_mul' (const 2) (rat_natCast.comp hτ)) (rat_natCast.comp hs))

private theorem opticsToDBSCAN_mem_iff (z : OPTICSUCPInput) :
    z ∈ OPTICSUCPDecision ↔ opticsToDBSCAN z ∈ DBSCANUCPDecision := by
  change (z.ucp.k = 2 ∧ z.ucp ∈ UCPDecision (uOptics 1 z.s z.tau)) ↔
    (z.ucp.k = 2 ∧ z.ucp ∈ UCPDecision (uDens 1 z.s ((2 * (z.tau : ℚ)) / (z.s : ℚ))))
  simp only [mem_ucpDecision_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ exists_congr fun P ↦ and_congr_right fun _ ↦ by
      rw [uOptics_eq_uDens]

theorem polyTimeReducible_OPTICS_DBSCAN :
    PolyTimeReducible encOPTICSUCPInput encDBSCANUCPInput OPTICSUCPDecision DBSCANUCPDecision :=
  ⟨opticsToDBSCAN, computableInPolyTime_opticsToDBSCAN, opticsToDBSCAN_mem_iff⟩

private def yesOPTICS : OPTICSUCPInput :=
  ⟨⟨2, [[0, 1], [1, 0]], 2, 1⟩, 1, 0⟩

private def noOPTICS : OPTICSUCPInput :=
  ⟨⟨2, [[0, 2], [2, 0]], 2, 1⟩, 1, 1⟩

private lemma yesOPTICS_mem : yesOPTICS ∈ OPTICSUCPDecision := by
  have heq : opticsToDBSCAN yesOPTICS = yesDBSCAN := by
    unfold opticsToDBSCAN yesOPTICS yesDBSCAN
    ext <;> norm_num
  exact (opticsToDBSCAN_mem_iff yesOPTICS).mpr (heq ▸ yesDBSCAN_mem)

private lemma noOPTICS_notMem : noOPTICS ∉ OPTICSUCPDecision := by
  have heq : opticsToDBSCAN noOPTICS = noDBSCAN := by
    unfold opticsToDBSCAN noOPTICS noDBSCAN
    ext <;> norm_num
  exact fun h ↦ noDBSCAN_notMem (heq ▸ (opticsToDBSCAN_mem_iff noOPTICS).mp h)

private def fromFDCSToOPTICS (x : FDCSInstance) : OPTICSUCPInput :=
  let V := distinctNatList x.graph.vertices
  let n := V.length
  if decide (x.size = 0) || decide (n < x.size) then noOPTICS
  else if decide (x.size = n) then
    if graphConnectedBool x.graph V && decide (2 * x.minEdges ≤ graphAllEdgesTwice x.graph)
      then yesOPTICS
      else noOPTICS
  else
    ⟨⟨n, graphMetricMatrix x.graph, 2, (x.size : ℚ)⟩, x.size, x.minEdges⟩

private theorem computableInPolyTime_fromFDCSToOPTICS :
    ComputableInPolyTime fromFDCSToOPTICS encFDCS encOPTICSUCPInput := by
  have hG : ComputableInPolyTime FDCSInstance.graph encFDCS encGraph := by fun_prop
  have hverts : ComputableInPolyTime Graph.vertices encGraph (encList encNat) := by fun_prop
  have hV := computableInPolyTime_distinctNatList.comp (hverts.comp hG)
  have hn := (length_list encNat).comp hV
  have hn_bin := unary_to_binary.comp hn
  have hs : ComputableInPolyTime FDCSInstance.size encFDCS encNat := by fun_prop
  have hτ : ComputableInPolyTime FDCSInstance.minEdges encFDCS encNat := by fun_prop
  have hconn := computableInPolyTime_graphConnectedBool.comp (hG.prod hV)
  have hedg := unary_to_binary.comp (computableInPolyTime_graphAllEdgesTwice.comp hG)
  have hucp := encUCPInput_mk_polyTime hn
    (computableInPolyTime_graphMetricMatrix.comp hG) (const 2) (rat_natCast.comp hs)
  unfold fromFDCSToOPTICS
  dsimp only
  exact ite' (bool_or' (decide_eq' hs (const 0)) (binary_lt' hn_bin hs))
    (const noOPTICS)
    (ite' (decide_eq' hs hn_bin)
      (ite' (bool_and' hconn (binary_le' (binary_mul' (const 2) hτ) hedg))
        (const yesOPTICS)
        (const noOPTICS))
      (encOPTICSUCPInput_mk_polyTime hucp hs hτ))

theorem polyTimeReducible_FDCS_OPTICSUCPDecision :
    PolyTimeReducible encFDCS encOPTICSUCPInput FixedDensityConnectedSubgraph
      OPTICSUCPDecision := by
  refine ⟨fromFDCSToOPTICS, computableInPolyTime_fromFDCSToOPTICS, fun x ↦ ?_⟩
  rw [fromFDCSToDBSCAN_mem_iff x]
  unfold fromFDCSToOPTICS fromFDCSToDBSCAN
  dsimp only
  by_cases h1 : (decide (x.size = 0) ||
      decide ((distinctNatList x.graph.vertices).length < x.size)) = true
  · simp only [h1, ↓reduceIte]
    exact ⟨fun h ↦ (noDBSCAN_notMem h).elim, fun h ↦ (noOPTICS_notMem h).elim⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : decide (x.size = (distinctNatList x.graph.vertices).length) = true
    · simp only [h2, ↓reduceIte]
      by_cases h3 : (graphConnectedBool x.graph (distinctNatList x.graph.vertices) &&
          decide (2 * x.minEdges ≤ graphAllEdgesTwice x.graph)) = true
      · simp only [h3, ↓reduceIte]
        exact ⟨fun _ ↦ yesOPTICS_mem, fun _ ↦ yesDBSCAN_mem⟩
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun h ↦ (noDBSCAN_notMem h).elim, fun h ↦ (noOPTICS_notMem h).elim⟩
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      exact (opticsToDBSCAN_mem_iff
        ⟨⟨(distinctNatList x.graph.vertices).length, graphMetricMatrix x.graph, 2,
          (x.size : ℚ)⟩, x.size, x.minEdges⟩).symm

/-- **Theorem 4.10 (`thm:optics:nphard`, `main.tex:875`) — NP-Hardness and NP-Completeness of
Optimal OPTICS Extraction**: `OPTICSUCPDecision` is `NP`-hard and `NP`-complete. -/
theorem opticsUCPDecision_npHard : NPHard encOPTICSUCPInput OPTICSUCPDecision :=
  FixedDensityConnectedSubgraph_npHard.trans polyTimeReducible_FDCS_OPTICSUCPDecision

theorem opticsUCPDecision_npComplete : NPComplete encOPTICSUCPInput OPTICSUCPDecision :=
  ⟨polyTimeReducible_OPTICS_DBSCAN.mem_NP dbscanUCPDecision_mem_NP, opticsUCPDecision_npHard⟩

end Papers.arxiv_2603_00210
