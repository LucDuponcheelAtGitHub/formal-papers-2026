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

public import PaperLib.Computability.Complexity.TwoMeansHardness
public import Papers.arxiv_2603_00210.UniversalHardness

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Case Studies in Clustering Paradigms: Spectral Balanced Cuts and BIRCH CF-Trees

This module formalizes Sections 4.5 and 4.6 of Angshul Majumdar, *"Universal NP-Hardness of
Clustering under General Utilities"* (`arXiv:2603.00210`), under standard Lean axioms:

- **Section 4.5 — Spectral Clustering and Balanced Graph Cuts** (`cutEdges`, `uBisect`,
  `polyTimeVerifiable_uBisect`, `spectral_ucp_specialization` for `prop:spectral:ucp` at
  `main.tex:953`, and `ucpDecision_uBisect_npComplete` for `thm:spectral:nphard` at
  `main.tex:970`).
- **Section 4.6 — BIRCH CF-Tree Summarization** (`birch_cf_identity` for `eq:birch:cf_identity` at
  `main.tex:1052`, `birch_opt_centroid` for `lem:birch:opt_centroid` at `main.tex:1058`, `RatCF`,
  `birchRatPartitionCost`, `uBirch`, `BIRCHUCPDecision`, `birch_ucp_specialization`,
  `mem_birchUCPDecision_iff_le_optUCP`, and `birchUCPDecision_mem_NP` for `prop:birch:ucp_fixed`
  at `main.tex:1112`, and `birchUCPDecision_npComplete` for `thm:birch:nphard_fixed` at
  `main.tex:1123`). -/

public section

namespace Papers.arxiv_2603_00210

open Finset PaperLib PaperLib.Statistics.Clustering PaperLib.Computability.Complexity
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open scoped InnerProductSpace

private lemma sum_map_range_rat_sb (n : ℕ) (f : ℕ → ℚ) :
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

/-! ### 1. Section 4.5: Spectral Clustering and Balanced Graph Cuts (`main.tex:910–1017`) -/

/-- Number of edges of `G` crossing the cut `(S, V \ S)` (`main.tex:923`). -/
@[expose]
noncomputable def cutEdges {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) : ℕ := by
  classical
  exact (G.interedges S Sᶜ).card

theorem cutEdges_compl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) : cutEdges G Sᶜ = cutEdges G S := by
  classical
  unfold cutEdges
  rw [compl_compl]
  exact Finset.card_bij (fun p _ ↦ (p.2, p.1))
    (fun p hp ↦ by
      rw [SimpleGraph.mem_interedges_iff] at hp ⊢
      exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩)
    (fun p₁ _ p₂ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
    (fun p hp ↦ ⟨(p.2, p.1), by
      rw [SimpleGraph.mem_interedges_iff] at hp ⊢
      exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩, rfl⟩)

/-- Fixed balanced-cut utility `U_bis(Π; d)` (`eq:spectral:U_bisect`, `main.tex:944`): returns
`- cut_ε(C₁, C₂)` on balanced `2`-partitions (`|C₁| = |C₂| = n / 2`) and `- n²` otherwise. -/
@[expose]
noncomputable def uBisect (ε : ℚ) : PartitionUtilityFamily :=
  fun {n} P d ↦
    if P.parts.card = 2 ∧ ∀ C ∈ P.parts, 2 * C.card = n
      then - ((∑ C ∈ P.parts, cutEdges (epsGraph d ε) C : ℕ) : ℚ) / 2
      else - ((n : ℚ) ^ 2)

/-- On any `2`-partition `P = {C₁, C₂}`, `C₂ = C₁ᶜ` and
`(∑_{C ∈ P} cutEdges G C) / 2 = cutEdges G C₁`. -/
theorem sum_cutEdges_twoPartition {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {P : Finpartition (univ : Finset V)} {C₁ C₂ : Finset V} (hne : C₁ ≠ C₂)
    (hparts : P.parts = {C₁, C₂}) :
    C₂ = C₁ᶜ ∧ ∑ C ∈ P.parts, cutEdges G C = 2 * cutEdges G C₁ := by
  have hC1P : C₁ ∈ P.parts := by rw [hparts]; exact mem_insert_self C₁ {C₂}
  have hC2P : C₂ ∈ P.parts := by rw [hparts]; exact mem_insert_of_mem (mem_singleton_self C₂)
  have hdisj : Disjoint C₁ C₂ := P.disjoint hC1P hC2P hne
  have hunion : C₁ ∪ C₂ = univ := by
    have hs := P.sup_parts
    simpa only [hparts, sup_insert, sup_singleton, id_eq] using hs
  have hcompl : C₂ = C₁ᶜ := by
    ext x
    simp only [mem_compl]
    constructor
    · intro hx2 hx1
      exact Finset.disjoint_left.mp hdisj hx1 hx2
    · intro hx1
      have hxu : x ∈ C₁ ∪ C₂ := by rw [hunion]; exact mem_univ x
      exact (mem_union.mp hxu).resolve_left hx1
  refine ⟨hcompl, ?_⟩
  rw [hparts, sum_pair hne, hcompl, cutEdges_compl, Nat.two_mul]

private def uBisectEvalCode (ε : ℚ) (p : UCPInput × List ℕ) : ℚ :=
  let n := p.1.n
  let dist := p.1.dist
  let assign := p.2
  let c0Len := ((List.range n).filter fun i ↦ decide (assign.getD i 0 = 0)).length
  if decide (p.1.k = 2) && decide (2 * c0Len = n) then
    - (((List.range n).map fun u ↦
        ((List.range n).map fun v ↦
          if decide (assign.getD u 0 = 0) && decide (assign.getD v 0 = 1) &&
              (decide (distEntry dist u v ≤ ε) || decide (distEntry dist v u ≤ ε))
            then (1 : ℚ) else 0).sum).sum)
  else - ((n : ℚ) * (n : ℚ))

/-- `uBisect ε` satisfies Assumption 3.2 (`PolyTimeVerifiable`, `main.tex:951`). -/
theorem polyTimeVerifiable_uBisect (ε : ℚ) : PolyTimeVerifiable (uBisect ε) := by
  let E := encPair encUCPInput (encList encNat)
  have hx : ComputableInPolyTime (fun p : UCPInput × List ℕ ↦ p.1) E encUCPInput := fst _ _
  have hn := encUCPInput_n_polyTime hx
  have hn_bin := unary_to_binary.comp hn
  have hdist := encUCPInput_dist_polyTime hx
  have hk := encUCPInput_k_polyTime hx
  have hasg : ComputableInPolyTime (fun p : UCPInput × List ℕ ↦ p.2) E (encList encNat) := snd _ _
  have hc0 : ComputableInPolyTime
      (fun p : UCPInput × List ℕ ↦
        ((List.range p.1.n).filter fun i ↦ decide (p.2.getD i 0 = 0)).length)
      E encNat :=
    unary_to_binary.comp ((length_list encUnary).comp
      (filterWithInput (ComputableInPolyTime.range.comp hn)
        (decide_eq' (listGetDWithInput (hasg.comp (fst _ _)) (snd _ _) 0) (const 0))))
  have hcut : ComputableInPolyTime
      (fun p : UCPInput × List ℕ ↦
        ((List.range p.1.n).map fun u ↦
          ((List.range p.1.n).map fun v ↦
            if decide (p.2.getD u 0 = 0) && decide (p.2.getD v 0 = 1) &&
                (decide (distEntry p.1.dist u v ≤ ε) || decide (distEntry p.1.dist v u ≤ ε))
              then (1 : ℚ) else 0).sum).sum)
      E encRat := by
    refine computableInPolyTime_rat_listSum' (mapWithInput (ComputableInPolyTime.range.comp hn) ?_)
    refine computableInPolyTime_rat_listSum'
      (mapWithInput (ComputableInPolyTime.range.comp (hn.comp (fst _ _))) ?_)
    let E₂ := encPair (encPair E encUnary) encUnary
    have hp₀ : ComputableInPolyTime (fun q : ((UCPInput × List ℕ) × ℕ) × ℕ ↦ q.1.1) E₂ E :=
      (fst _ _).comp (fst _ _)
    have hu : ComputableInPolyTime (fun q : ((UCPInput × List ℕ) × ℕ) × ℕ ↦ q.1.2) E₂ encUnary :=
      (snd _ _).comp (fst _ _)
    have hv : ComputableInPolyTime (fun q : ((UCPInput × List ℕ) × ℕ) × ℕ ↦ q.2) E₂ encUnary :=
      snd _ _
    have hu0 := decide_eq' (listGetDWithInput (hasg.comp hp₀) hu 0) (const 0)
    have hv1 := decide_eq' (listGetDWithInput (hasg.comp hp₀) hv 0) (const 1)
    have hd1 := rat_le' (computableInPolyTime_distEntry_unary (hdist.comp hp₀) hu hv) (const ε)
    have hd2 := rat_le' (computableInPolyTime_distEntry_unary (hdist.comp hp₀) hv hu) (const ε)
    exact ite' (bool_and' (bool_and' hu0 hv1) (bool_or' hd1 hd2)) (const 1) (const 0)
  have hpoly : ComputableInPolyTime (uBisectEvalCode ε) E encRat := by
    unfold uBisectEvalCode
    dsimp only
    exact ite'
      (bool_and' (decide_eq' hk (const 2)) (decide_eq' (binary_mul' (const 2) hc0) hn_bin))
      (rat_neg' hcut)
      (rat_neg' (rat_mul' (rat_natCast.comp hn_bin) (rat_natCast.comp hn_bin)))
  refine ⟨uBisectEvalCode ε, hpoly, fun x assign h ↦ ?_⟩
  set P := partitionOfAssign h
  have hPcard : P.parts.card = x.k := mem_kPartitions_iff.mp (partitionOfAssign_mem_kPartitions h)
  let C₀ : Finset (Fin x.n) := univ.filter fun i : Fin x.n ↦ assign.getD i.1 0 = 0
  let C₁ : Finset (Fin x.n) := univ.filter fun i : Fin x.n ↦ assign.getD i.1 0 = 1
  have hc0_len : ((List.range x.n).filter fun i ↦ decide (assign.getD i 0 = 0)).length =
      C₀.card := by
    have hrange_fin : List.range x.n = (List.finRange x.n).map Fin.val :=
      List.ext_getElem (by simp) fun i _ _ ↦ by simp
    have heq : ((List.range x.n).filter fun i ↦ decide (assign.getD i 0 = 0)) =
        ((List.finRange x.n).filter fun i : Fin x.n ↦ decide (assign.getD i.1 0 = 0)).map
          Fin.val := by
      rw [hrange_fin, List.filter_map]
      rfl
    rw [heq, List.length_map,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange x.n).filter _)]
    congr 1
    ext i
    simp [C₀]
  unfold uBisectEvalCode uBisect
  dsimp only
  rw [hc0_len]
  by_cases hbal : x.k = 2 ∧ 2 * C₀.card = x.n
  · have hrange2 : (Finset.range 2 : Finset ℕ) = {0, 1} := by decide
    have hparts2 : P.parts = {C₀, C₁} := by
      simp only [P, partitionOfAssign_parts, C₀, C₁]
      rw [hbal.1, hrange2, image_insert, image_singleton]
    have hne01 : C₀ ≠ C₁ := by
      intro hEq
      have hsing : ({C₀, C₁} : Finset (Finset (Fin x.n))) = {C₁} := by
        rw [hEq, insert_eq_of_mem (mem_singleton_self C₁)]
      rw [hparts2, hsing, card_singleton] at hPcard
      omega
    have ⟨hC₁_compl, hsum_cut⟩ := sum_cutEdges_twoPartition (epsGraph (ucpDist x) ε) hne01 hparts2
    have hC₁_card : 2 * C₁.card = x.n := by
      have h12 : C₀.card + C₁.card = x.n := by
        rw [hC₁_compl, card_add_card_compl, Fintype.card_fin]
      omega
    have hall_bal : P.parts.card = 2 ∧ ∀ C ∈ P.parts, 2 * C.card = x.n := by
      refine ⟨hPcard.trans hbal.1, fun C hC ↦ ?_⟩
      rw [hparts2] at hC
      rcases mem_insert.mp hC with rfl | h1
      · exact hbal.2
      · rw [mem_singleton.mp h1]; exact hC₁_card
    have hb : (decide (x.k = 2) && decide (2 * C₀.card = x.n)) = true := by
      simp [hbal.1, hbal.2]
    rw [hb]
    have hcut_eq :
        ((List.range x.n).map fun u ↦
          ((List.range x.n).map fun v ↦
            if decide (assign.getD u 0 = 0) && decide (assign.getD v 0 = 1) &&
                (decide (distEntry x.dist u v ≤ ε) || decide (distEntry x.dist v u ≤ ε))
              then (1 : ℚ) else 0).sum).sum =
        (cutEdges (epsGraph (ucpDist x) ε) C₀ : ℚ) := by
      classical
      rw [sum_map_range_rat_sb, ← Fin.sum_univ_eq_sum_range]
      have dinner : ∀ u : Fin x.n,
          ((List.range x.n).map fun v ↦
            if decide (assign.getD u.1 0 = 0) && decide (assign.getD v 0 = 1) &&
                (decide (distEntry x.dist u.1 v ≤ ε) || decide (distEntry x.dist v u.1 ≤ ε))
              then (1 : ℚ) else 0).sum =
          ∑ v : Fin x.n,
            if u ∈ C₀ ∧ v ∈ C₀ᶜ ∧ (epsGraph (ucpDist x) ε).Adj u v then (1 : ℚ) else 0 := by
        intro u
        rw [sum_map_range_rat_sb, ← Fin.sum_univ_eq_sum_range]
        refine sum_congr rfl fun v _ ↦ ?_
        by_cases hcond : u ∈ C₀ ∧ v ∈ C₀ᶜ ∧ (epsGraph (ucpDist x) ε).Adj u v
        · have hu0 : assign.getD u.1 0 = 0 := (mem_filter.mp hcond.1).2
          have hvC₁ : v ∈ C₁ := by rw [hC₁_compl]; exact hcond.2.1
          have hv1 : assign.getD v.1 0 = 1 := (mem_filter.mp hvC₁).2
          have hd : distEntry x.dist u.1 v.1 ≤ ε ∨ distEntry x.dist v.1 u.1 ≤ ε :=
            (epsGraph_adj_iff (ucpDist x) ε u v).mp hcond.2.2 |>.2
          have hb' : (decide (assign.getD u.1 0 = 0) && decide (assign.getD v.1 0 = 1) &&
              (decide (distEntry x.dist u.1 v.1 ≤ ε) ||
                decide (distEntry x.dist v.1 u.1 ≤ ε))) = true := by
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
            exact ⟨⟨hu0, hv1⟩, hd⟩
          rw [hb', eval_ite_pos rfl, eval_ite_pos hcond]
        · have hb' : (decide (assign.getD u.1 0 = 0) && decide (assign.getD v.1 0 = 1) &&
              (decide (distEntry x.dist u.1 v.1 ≤ ε) ||
                decide (distEntry x.dist v.1 u.1 ≤ ε))) = false := by
            rw [Bool.eq_false_iff]; intro ht
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ht
            have huC₀ : u ∈ C₀ := mem_filter.mpr ⟨mem_univ _, ht.1.1⟩
            have hvC₁ : v ∈ C₁ := mem_filter.mpr ⟨mem_univ _, ht.1.2⟩
            have hv_compl : v ∈ C₀ᶜ := hC₁_compl ▸ hvC₁
            have huv_ne : u ≠ v := fun hEq ↦ by subst hEq; omega
            exact hcond ⟨huC₀, hv_compl, (epsGraph_adj_iff (ucpDist x) ε u v).mpr ⟨huv_ne, ht.2⟩⟩
          rw [hb', eval_ite_neg Bool.false_ne_true, eval_ite_neg hcond]
      rw [sum_congr rfl fun u _ ↦ dinner u]
      unfold cutEdges
      have hcard_prod : (((epsGraph (ucpDist x) ε).interedges C₀ C₀ᶜ).card : ℚ) =
          ∑ q ∈ (univ : Finset (Fin x.n)) ×ˢ univ,
            if q.1 ∈ C₀ ∧ q.2 ∈ C₀ᶜ ∧ (epsGraph (ucpDist x) ε).Adj q.1 q.2
              then (1 : ℚ) else 0 := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        congr 2
        ext ⟨u, v⟩
        simp [SimpleGraph.mem_interedges_iff]
      rw [hcard_prod, sum_product]
    rw [eval_ite_pos rfl, eval_ite_pos hall_bal, hsum_cut, hcut_eq]
    push_cast
    ring
  · have hb : (decide (x.k = 2) && decide (2 * C₀.card = x.n)) = false := by
      rw [Bool.eq_false_iff]; intro ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      exact hbal ht
    have hnot_all : ¬(P.parts.card = 2 ∧ ∀ C ∈ P.parts, 2 * C.card = x.n) := by
      rintro ⟨hc2, hall⟩
      have hk2 : x.k = 2 := hPcard.symm.trans hc2
      have hC₀_mem : C₀ ∈ P.parts := by
        simp only [P, partitionOfAssign_parts, C₀]
        exact mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩
      exact hbal ⟨hk2, hall C₀ hC₀_mem⟩
    rw [hb, eval_ite_neg Bool.false_ne_true, eval_ite_neg hnot_all]
    ring

/-- **Proposition 4.11 (`prop:spectral:ucp`, `main.tex:953`) — UCP Specialization for Spectral
Balanced-Cut Clustering**: `uBisect ε` satisfies Assumption 3.2 and
`UCPDecision (uBisect ε) ∈ NP`. -/
theorem spectral_ucp_specialization (ε : ℚ) :
    PolyTimeVerifiable (uBisect ε) ∧
    UCPDecision (uBisect ε) ∈ NP encUCPInput :=
  ⟨polyTimeVerifiable_uBisect ε, ucpDecision_mem_NP (polyTimeVerifiable_uBisect ε)⟩

private lemma isMetricMatrix_two_const_sb (c : ℚ) (hc : 1 ≤ c ∧ c ≤ 2) :
    IsMetricMatrix 2 [[0, c], [c, 0]] := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j l ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp <;> linarith
  · fin_cases i <;> fin_cases j <;> simp <;> linarith
  · fin_cases i <;> fin_cases j <;> simp
  · fin_cases i <;> fin_cases j <;> fin_cases l <;> simp <;> linarith

private lemma twoPointSingletonPartition_sb :
    ∃ P ∈ kPartitions (Fin 2) 2, ({0} : Finset (Fin 2)) ∈ P.parts := by
  have hvalid : IsValidKAssign 2 2 [0, 1] := by
    refine ⟨by decide, by decide, by decide, fun i hi ↦ ?_, fun a ha ↦ ?_⟩
    · interval_cases i <;> simp
    · interval_cases a
      · exact ⟨0, by decide, by simp⟩
      · exact ⟨1, by decide, by simp⟩
  let P := partitionOfAssign hvalid
  refine ⟨P, partitionOfAssign_mem_kPartitions hvalid, ?_⟩
  simp only [P, partitionOfAssign_parts]
  refine mem_image.mpr ⟨0, mem_range.mpr (by decide), ?_⟩
  ext i
  fin_cases i <;> simp

private def yesBisect : UCPInput :=
  ⟨2, [[0, 2], [2, 0]], 2, 0⟩

private def noBisect : UCPInput :=
  ⟨2, [[0, 1], [1, 0]], 2, 0⟩

private lemma yesBisect_mem : yesBisect ∈ UCPDecision (uBisect 1) := by
  unfold yesBisect
  rw [mem_ucpDecision_iff]
  dsimp only
  obtain ⟨P, hPk, _⟩ := twoPointSingletonPartition_sb
  refine ⟨isMetricMatrix_two_const_sb 2 ⟨by norm_num, le_rfl⟩, by decide, by decide, P, hPk, ?_⟩
  have hcard2 : P.parts.card = 2 := mem_kPartitions_iff.mp hPk
  have hall_card : ∀ C ∈ P.parts, 2 * C.card = 2 := by
    intro C hC
    have hsum := sum_card_parts P
    rw [Fintype.card_fin] at hsum
    obtain ⟨A, B, hAB, hparts⟩ := card_eq_two.mp hcard2
    rw [hparts, sum_pair hAB] at hsum
    have hApos := (P.nonempty_of_mem_parts (by rw [hparts]; exact mem_insert_self A {B})).card_pos
    have hBpos := (P.nonempty_of_mem_parts
      (by rw [hparts]; exact mem_insert_of_mem (mem_singleton_self B))).card_pos
    rw [hparts] at hC
    rcases mem_insert.mp hC with rfl | hCB
    · omega
    · rw [mem_singleton.mp hCB]; omega
  have hcut0 : ∀ C ∈ P.parts, cutEdges (epsGraph (ucpDist ⟨2, [[0, 2], [2, 0]], 2, 0⟩) 1) C =
      0 := by
    intro C _
    classical
    unfold cutEdges
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    rintro ⟨u, v⟩ hp
    rw [SimpleGraph.mem_interedges_iff] at hp
    rcases hp with ⟨_, _, hadj⟩
    rw [epsGraph_adj_iff] at hadj
    rcases hadj with ⟨hne, hd⟩
    fin_cases u <;> fin_cases v
    · exact hne rfl
    · simp [ucpDist_eq_distEntry] at hd
    · simp [ucpDist_eq_distEntry] at hd
    · exact hne rfl
  unfold uBisect
  have hcond : P.parts.card = 2 ∧ ∀ C ∈ P.parts, 2 * C.card = 2 := ⟨hcard2, hall_card⟩
  rw [eval_ite_pos hcond, sum_eq_zero hcut0]
  norm_num

private lemma noBisect_notMem : noBisect ∉ UCPDecision (uBisect 1) := by
  unfold noBisect
  rw [mem_ucpDecision_iff]
  dsimp only
  rintro ⟨_, _, _, P, _, hge⟩
  unfold uBisect at hge
  split_ifs at hge with hcond
  · obtain ⟨C₁, C₂, hCne, hparts⟩ := card_eq_two.mp hcond.1
    have ⟨_, hsum⟩ :=
      sum_cutEdges_twoPartition (epsGraph (ucpDist ⟨2, [[0, 1], [1, 0]], 2, 0⟩) 1) hCne hparts
    have hC1_card : C₁.card = 1 := by
      have := hcond.2 C₁ (by rw [hparts]; exact mem_insert_self C₁ {C₂}); omega
    obtain ⟨u₀, rfl⟩ := card_eq_one.mp hC1_card
    have hpos : 0 < cutEdges (epsGraph (ucpDist ⟨2, [[0, 1], [1, 0]], 2, 0⟩) 1) {u₀} := by
      classical
      unfold cutEdges
      refine card_pos.mpr ?_
      fin_cases u₀
      · refine ⟨(0, 1), ?_⟩
        rw [SimpleGraph.mem_interedges_iff, epsGraph_adj_iff]
        exact ⟨mem_singleton_self 0, by simp, by decide, Or.inl (by simp [ucpDist_eq_distEntry])⟩
      · refine ⟨(1, 0), ?_⟩
        rw [SimpleGraph.mem_interedges_iff, epsGraph_adj_iff]
        exact ⟨mem_singleton_self 1, by simp, by decide, Or.inl (by simp [ucpDist_eq_distEntry])⟩
    rw [hsum] at hge
    push_cast at hge
    have hpos_q :
        (1 : ℚ) ≤ (cutEdges (epsGraph (ucpDist ⟨2, [[0, 1], [1, 0]], 2, 0⟩) 1) {u₀} : ℚ) :=
      by exact_mod_cast hpos
    linarith
  · norm_num at hge

/-- Polynomial-time reduction `(G, B) ↦ (V, d_G, k = 2, T = -B)` from `MinimumBisection` to
`UCPDecision (uBisect 1)` (`main.tex:976–993`). -/
def fromMinimumBisection (x : MinimumBisectionInstance) : UCPInput :=
  let n := (distinctNatList x.graph.vertices).length
  if decide (n = 0) then yesBisect
  else if !decide (n % 2 = 0) then noBisect
  else ⟨n, graphMetricMatrix x.graph, 2, - (x.bound : ℚ)⟩

theorem computableInPolyTime_fromMinimumBisection :
    ComputableInPolyTime fromMinimumBisection encMinimumBisection encUCPInput := by
  have hG : ComputableInPolyTime MinimumBisectionInstance.graph encMinimumBisection encGraph :=
    by fun_prop
  have hverts : ComputableInPolyTime Graph.vertices encGraph (encList encNat) := by fun_prop
  have hV := computableInPolyTime_distinctNatList.comp (hverts.comp hG)
  have hn := (length_list encNat).comp hV
  have hn_bin := unary_to_binary.comp hn
  have hB : ComputableInPolyTime MinimumBisectionInstance.bound encMinimumBisection encNat :=
    by fun_prop
  unfold fromMinimumBisection
  dsimp only
  exact ite' (decide_eq' hn (const 0)) (const yesBisect)
    (ite' (bool_not.comp (decide_eq' (binary_mod' hn_bin (const 2)) (const 0)))
      (const noBisect)
      (encUCPInput_mk_polyTime hn (computableInPolyTime_graphMetricMatrix.comp hG) (const 2)
        (rat_neg' (rat_natCast.comp hB))))

/-- `MinimumBisection` reduces in polynomial time to `UCPDecision (uBisect 1)`. -/
theorem polyTimeReducible_MinimumBisection_ucpDecision_uBisect :
    PolyTimeReducible encMinimumBisection encUCPInput MinimumBisection
      (UCPDecision (uBisect 1)) := by
  refine ⟨fromMinimumBisection, computableInPolyTime_fromMinimumBisection, fun x ↦ ?_⟩
  unfold fromMinimumBisection
  dsimp only
  set n := (distinctNatList x.graph.vertices).length
  have hcard_V : Fintype.card {v // v ∈ x.graph.vertices} = n :=
    Fintype.card_congr (graphVertexEquiv x.graph).symm |>.trans (Fintype.card_fin n)
  by_cases hn0 : n = 0
  · simp only [decide_eq_true hn0, ↓reduceIte]
    refine ⟨fun _ ↦ yesBisect_mem, fun _ ↦ ⟨∅, ?_, Nat.zero_le _⟩⟩
    rw [card_empty, hcard_V, hn0]
  · simp only [decide_eq_false hn0, Bool.false_eq_true, ↓reduceIte]
    by_cases heven : n % 2 = 0
    · simp only [decide_eq_true heven, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hn2 : 2 ≤ n := by omega
      let ucp₀ : UCPInput := ⟨n, graphMetricMatrix x.graph, 2, - (x.bound : ℚ)⟩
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
        rw [hd_eq]; exact epsGraph_graphDist_one Gfin
      have hcut_equiv : ∀ S : Finset {v // v ∈ x.graph.vertices},
          cutEdges Gfin (S.map (graphVertexEquiv x.graph).symm.toEmbedding) =
            (x.graph.induced.interedges S Sᶜ).card := by
        intro S
        classical
        unfold cutEdges
        refine Finset.card_bij
          (fun (p : Fin n × Fin n) _ ↦ (graphVertexEquiv x.graph p.1, graphVertexEquiv x.graph p.2))
          (fun p hp ↦ by
            rw [SimpleGraph.mem_interedges_iff] at hp ⊢
            refine ⟨?_, ?_, hp.2.2⟩
            · obtain ⟨u, hu, hEq⟩ := mem_map.mp hp.1
              have : graphVertexEquiv x.graph p.1 = u := by
                rw [← hEq]; exact (graphVertexEquiv x.graph).apply_symm_apply u
              exact this ▸ hu
            · rw [mem_compl]
              intro hmem
              have hm : (graphVertexEquiv x.graph).symm (graphVertexEquiv x.graph p.2) ∈
                  S.map (graphVertexEquiv x.graph).symm.toEmbedding :=
                mem_map_of_mem _ hmem
              simp only [Equiv.symm_apply_apply] at hm
              exact (mem_compl.mp hp.2.1) hm)
          (fun p₁ _ p₂ _ h ↦ Prod.ext
            ((graphVertexEquiv x.graph).injective (Prod.mk.inj h).1)
            ((graphVertexEquiv x.graph).injective (Prod.mk.inj h).2))
          (fun q hq ↦ by
            rw [SimpleGraph.mem_interedges_iff] at hq
            refine ⟨((graphVertexEquiv x.graph).symm q.1, (graphVertexEquiv x.graph).symm q.2),
              ?_, by simp⟩
            rw [SimpleGraph.mem_interedges_iff]
            refine ⟨mem_map_of_mem _ hq.1, mem_compl.mpr fun hm ↦ ?_, ?_⟩
            · obtain ⟨u, hu, hEq⟩ := mem_map.mp hm
              have huq : u = q.2 := (graphVertexEquiv x.graph).symm.injective hEq
              exact (mem_compl.mp hq.2.1) (huq ▸ hu)
            · change x.graph.induced.Adj
                (graphVertexEquiv x.graph ((graphVertexEquiv x.graph).symm q.1))
                (graphVertexEquiv x.graph ((graphVertexEquiv x.graph).symm q.2))
              simpa using hq.2.2)
      rw [mem_ucpDecision_iff]
      dsimp only [ucp₀]
      constructor
      · rintro ⟨S, hScard, hcut⟩
        rw [hcard_V] at hScard
        let C₁ : Finset (Fin n) := S.map (graphVertexEquiv x.graph).symm.toEmbedding
        let C₂ : Finset (Fin n) := C₁ᶜ
        have hC₁_card : 2 * C₁.card = n := by rwa [card_map]
        have hC₂_card : 2 * C₂.card = n := by
          dsimp [C₂]
          rw [card_compl, Fintype.card_fin]
          omega
        have hC₁_ne : C₁.Nonempty := card_pos.mp (by omega)
        have hC₂_ne : C₂.Nonempty := card_pos.mp (by omega)
        have hCne : C₁ ≠ C₂ := fun hEq ↦ by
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
        have hPk : P ∈ kPartitions (Fin n) 2 := mem_kPartitions_iff.mpr (card_pair hCne)
        refine ⟨isMetricMatrix_graphMetricMatrix x.graph, Nat.le_add_left 1 1, hn2, P, hPk, ?_⟩
        change - (x.bound : ℚ) ≤ uBisect 1 P (ucpDist ucp₀)
        unfold uBisect
        rw [heps_eq]
        have hbal : P.parts.card = 2 ∧ ∀ C ∈ P.parts, 2 * C.card = n := by
          refine ⟨card_pair hCne, fun C hC ↦ ?_⟩
          rcases mem_insert.mp hC with rfl | h1
          · exact hC₁_card
          · rw [mem_singleton.mp h1]; exact hC₂_card
        have ⟨_, hsum⟩ := sum_cutEdges_twoPartition Gfin hCne (rfl : P.parts = {C₁, C₂})
        rw [eval_ite_pos hbal, hsum, hcut_equiv S]
        push_cast
        have hq : ((x.graph.induced.interedges S Sᶜ).card : ℚ) ≤ (x.bound : ℚ) := by
          exact_mod_cast hcut
        linarith
      · rintro ⟨_, _, _, P, _, hge⟩
        change - (x.bound : ℚ) ≤ uBisect 1 P (ucpDist ucp₀) at hge
        unfold uBisect at hge
        rw [heps_eq] at hge
        split_ifs at hge with hbal
        · obtain ⟨C₁, C₂, hCne, hparts⟩ := card_eq_two.mp hbal.1
          have ⟨_, hsum⟩ := sum_cutEdges_twoPartition Gfin hCne hparts
          let S : Finset {v // v ∈ x.graph.vertices} :=
            C₁.map (graphVertexEquiv x.graph).toEmbedding
          have hmap_back : S.map (graphVertexEquiv x.graph).symm.toEmbedding = C₁ := by
            ext i; simp [S]
          have hScard : 2 * S.card = Fintype.card {v // v ∈ x.graph.vertices} := by
            rw [card_map, hcard_V]
            exact hbal.2 C₁ (by rw [hparts]; exact mem_insert_self C₁ {C₂})
          rw [hsum, ← hmap_back, hcut_equiv S] at hge
          push_cast at hge
          have hle_q : ((x.graph.induced.interedges S Sᶜ).card : ℚ) ≤ (x.bound : ℚ) := by
            linarith
          exact ⟨S, hScard, by exact_mod_cast hle_q⟩
        · have hB_ge : n * n ≤ x.bound := by
            have hq : ((n * n : ℕ) : ℚ) ≤ (x.bound : ℚ) := by push_cast; linarith
            exact_mod_cast hq
          obtain ⟨S, _, hScard⟩ :=
            exists_subset_card_eq (s := (univ : Finset {v // v ∈ x.graph.vertices}))
              (n := n / 2) (by rw [card_univ, hcard_V]; omega)
          refine ⟨S, by rw [hScard, hcard_V]; omega, ?_⟩
          have hmax : (x.graph.induced.interedges S Sᶜ).card ≤ n * n := by
            calc
              (x.graph.induced.interedges S Sᶜ).card ≤ (S ×ˢ Sᶜ).card :=
                card_le_card fun ⟨u, v⟩ hp ↦ by
                  rw [SimpleGraph.mem_interedges_iff] at hp
                  exact mem_product.mpr ⟨hp.1, hp.2.1⟩
              _ = S.card * (Sᶜ : Finset _).card := card_product S Sᶜ
              _ ≤ n * n := Nat.mul_le_mul ((card_le_univ S).trans_eq hcard_V)
                ((card_le_univ Sᶜ).trans_eq hcard_V)
          exact hmax.trans hB_ge
    · simp only [decide_eq_false heven, Bool.not_false, ↓reduceIte]
      refine ⟨fun ⟨S, hScard, _⟩ ↦ ?_, fun h ↦ (noBisect_notMem h).elim⟩
      rw [hcard_V] at hScard
      omega

/-- **Theorem 4.13 (`thm:spectral:nphard`, `main.tex:970`) — NP-Hardness and NP-Completeness of
Spectral Balanced-Cut Optimality**: `UCPDecision (uBisect 1)` is `NP`-hard and `NP`-complete. -/
theorem ucpDecision_uBisect_npHard : NPHard encUCPInput (UCPDecision (uBisect 1)) :=
  MinimumBisection_npHard.trans polyTimeReducible_MinimumBisection_ucpDecision_uBisect

theorem ucpDecision_uBisect_npComplete : NPComplete encUCPInput (UCPDecision (uBisect 1)) :=
  ⟨ucpDecision_mem_NP (polyTimeVerifiable_uBisect 1), ucpDecision_uBisect_npHard⟩

/-! ### 2. Section 4.6: BIRCH CF-Tree Summarization (`main.tex:1019–1163`) -/

/-- **CF Sum-of-Squares Identity (`eq:birch:cf_identity`, `main.tex:1052`)**:
for any finite point family `x : ι → E` in a real inner-product space and center `μ : E`,
`∑_{i ∈ pts} ‖x_i - μ‖₂² = SS - 2 ⟪LS, μ⟫ + N ‖μ‖₂²`. -/
theorem birch_cf_identity {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (pts : Finset ι) (x : ι → E) (μ : E) :
    ∑ i ∈ pts, ‖x i - μ‖ ^ 2 =
      (∑ i ∈ pts, ‖x i‖ ^ 2) - 2 * ⟪∑ i ∈ pts, x i, μ⟫_ℝ + (pts.card : ℝ) * ‖μ‖ ^ 2 :=
  sum_norm_sub_sq_eq_cf pts x μ

/-- **Lemma 4.14 (`lem:birch:opt_centroid`, `main.tex:1058`) — Optimal Centers Given a Partition**:
for any macrocluster partition `P` of microclusters with positive counts `0 < (cf r).count`, the
aggregated centroid `cfOptimalCentroid cf C = LS(C) / N(C)` minimizes `birchWeightedCost` over all
center tuples `μ : P.parts → E` and attains minimum value `birchPartitionCost cf P`. -/
theorem birch_opt_centroid {M E : Type*} [Fintype M] [DecidableEq M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (cf : M → ClusteringFeature E) (hpos : ∀ r : M, 0 < (cf r).count)
    (P : Finpartition (univ : Finset M)) :
    (∀ μ : P.parts → E, birchPartitionCost cf P ≤ birchWeightedCost cf P μ) ∧
    birchWeightedCost cf P (fun C ↦ cfOptimalCentroid cf C.1) = birchPartitionCost cf P :=
  ⟨birchPartitionCost_le_birchWeightedCost cf hpos P,
   birchWeightedCost_optimalCentroids cf hpos P⟩

/-- Explicit rational clustering-feature (CF) triple `(N_r, LS_r, SS_r)` (`main.tex:1033`). -/
@[ext]
structure RatCF where
  /-- Number of points `N_r` aggregated into microcluster `r`. -/
  count : ℕ
  /-- Rational linear sum vector `LS_r ∈ ℚ^p`. -/
  linearSum : List ℚ
  /-- Rational squared-norm sum `SS_r ∈ ℚ`. -/
  squaredSum : ℚ
  deriving DecidableEq, Repr, Inhabited

/-- Multi-tape Turing-machine encoding of `RatCF`. -/
enc_structure encRatCF : RatCF where
  count : encNat,
  linearSum : (encList encRat),
  squaredSum : encRat

attribute [local fun_prop] encRatCF_count_polyTime encRatCF_linearSum_polyTime
  encRatCF_squaredSum_polyTime encRatCF_mk_polyTime

/-- Point count `N_r` of microcluster `r` in a CF list. -/
@[expose]
def ratCFCount (cfs : List RatCF) (r : ℕ) : ℕ :=
  (cfs.getD r ⟨0, [], 0⟩).count

/-- Coordinate `d` of linear sum `LS_r` of microcluster `r` in a CF list. -/
@[expose]
def ratCFLS (cfs : List RatCF) (r d : ℕ) : ℚ :=
  ((cfs.getD r ⟨0, [], 0⟩).linearSum).getD d 0

/-- Squared sum `SS_r` of microcluster `r` in a CF list. -/
@[expose]
def ratCFSS (cfs : List RatCF) (r : ℕ) : ℚ :=
  (cfs.getD r ⟨0, [], 0⟩).squaredSum

/-- Macrocluster cost `(∑_{r ∈ C} SS_r) - ‖LS(C)‖₂² / N(C)` (`eq:birch:partition_cost`,
`main.tex:1075`). -/
@[expose]
def birchRatClusterCost {M : ℕ} (p : ℕ) (cfs : List RatCF) (C : Finset (Fin M)) : ℚ :=
  (∑ r ∈ C, ratCFSS cfs r.1) -
    (∑ d ∈ Finset.range p, (∑ r ∈ C, ratCFLS cfs r.1 d) ^ 2) /
      ((∑ r ∈ C, ratCFCount cfs r.1 : ℕ) : ℚ)

/-- Total BIRCH final-stage CF partition cost `Φ_B(Π)` (`eq:birch:partition_cost`,
`main.tex:1072`). -/
@[expose]
def birchRatPartitionCost (M p : ℕ) (cfs : List RatCF)
    (P : Finpartition (univ : Finset (Fin M))) : ℚ :=
  ∑ C ∈ P.parts, birchRatClusterCost p cfs C

/-- Fixed BIRCH partition utility `U_birch(Π; d) = - Φ_B(Π)` (`eq:birch:U_birch_fixed`,
`main.tex:1104`). -/
@[expose]
def uBirch (M p : ℕ) (cfs : List RatCF)
    (P : Finpartition (univ : Finset (Fin M))) (_dist : Fin M → Fin M → ℚ) : ℚ :=
  - birchRatPartitionCost M p cfs P

/-- Encoded instance `(M, p, cfs, k, threshold)` of BIRCH final-stage UCP-Decision
(`main.tex:1097–1158`). -/
@[ext]
structure BIRCHUCPInput where
  /-- Number of microclusters `M = |ℛ|`, encoded in unary. -/
  M : ℕ
  /-- Ambient Euclidean dimension `p`, encoded in unary. -/
  p : ℕ
  /-- Explicit list of `M` rational CF triples. -/
  cfs : List RatCF
  /-- Target number of macroclusters `k`, encoded in binary. -/
  k : ℕ
  /-- Utility threshold `T ∈ ℚ` (`U_birch(Π) ≥ T`, i.e., `Φ_B(Π) ≤ -T`). -/
  threshold : ℚ
  deriving DecidableEq, Repr

/-- Multi-tape Turing-machine encoding of `BIRCHUCPInput`. -/
enc_structure encBIRCHUCPInput : BIRCHUCPInput where
  M : encUnary,
  p : encUnary,
  cfs : (encList encRatCF),
  k : encNat,
  threshold : encRat

attribute [local fun_prop] encBIRCHUCPInput_M_polyTime encBIRCHUCPInput_p_polyTime
  encBIRCHUCPInput_cfs_polyTime encBIRCHUCPInput_k_polyTime
  encBIRCHUCPInput_threshold_polyTime encBIRCHUCPInput_mk_polyTime

/-- **BIRCH Final-Stage UCP-Decision (`BIRCHUCPDecision`, `main.tex:1112–1125`)**:
given `M` nonempty microcluster CF triples (`N_r ≥ 1`), `1 ≤ k ≤ M`, and threshold `T`, decide
whether there exists a `k`-partition `Π` of `Fin M` attaining `- Φ_B(Π) ≥ T`. -/
@[expose]
def BIRCHUCPDecision : Set BIRCHUCPInput :=
  {x | (∀ r : Fin x.M, 1 ≤ ratCFCount x.cfs r.1) ∧
    1 ≤ x.k ∧ x.k ≤ x.M ∧
    ∃ P ∈ kPartitions (Fin x.M) x.k,
      x.threshold ≤ - birchRatPartitionCost x.M x.p x.cfs P}

private def birchClusterNCode (s : (BIRCHUCPInput × List ℕ) × ℕ) : ℚ :=
  ((List.range s.1.1.M).map fun r ↦
    if decide (s.1.2.getD r 0 = s.2) then (ratCFCount s.1.1.cfs r : ℚ) else 0).sum

private def birchClusterSSCode (s : (BIRCHUCPInput × List ℕ) × ℕ) : ℚ :=
  ((List.range s.1.1.M).map fun r ↦
    if decide (s.1.2.getD r 0 = s.2) then ratCFSS s.1.1.cfs r else 0).sum

private def birchClusterCoordSumCode (t : ((BIRCHUCPInput × List ℕ) × ℕ) × ℕ) : ℚ :=
  ((List.range t.1.1.1.M).map fun r ↦
    if decide (t.1.1.2.getD r 0 = t.1.2) then ratCFLS t.1.1.1.cfs r t.2 else 0).sum

private def birchClusterLSSqCode (s : (BIRCHUCPInput × List ℕ) × ℕ) : ℚ :=
  ((List.range s.1.1.p).map fun d ↦
    birchClusterCoordSumCode (s, d) * birchClusterCoordSumCode (s, d)).sum

private def birchClusterEvalCode (x : BIRCHUCPInput) (assign : List ℕ) (a : ℕ) : ℚ :=
  birchClusterSSCode ((x, assign), a) -
    birchClusterLSSqCode ((x, assign), a) / birchClusterNCode ((x, assign), a)

private def birchCostEvalCode (q : BIRCHUCPInput × List ℕ) : ℚ :=
  (((List.range q.1.M).filter fun a ↦ decide (a < q.1.k)).map fun a ↦
    birchClusterEvalCode q.1 q.2 a).sum

private theorem computableInPolyTime_birchClusterNCode :
    ComputableInPolyTime birchClusterNCode
      (encPair (encPair encBIRCHUCPInput (encList encNat)) encUnary) encRat := by
  let E₁ := encPair (encPair encBIRCHUCPInput (encList encNat)) encUnary
  have hx₁ := encBIRCHUCPInput_M_polyTime ((fst _ _).comp (fst _ _ : ComputableInPolyTime _ E₁ _))
  let E₂ := encPair E₁ encUnary
  have hcf : ComputableInPolyTime
      (fun u : ((BIRCHUCPInput × List ℕ) × ℕ) × ℕ ↦ u.1.1.1.cfs.getD u.2 ⟨0, [], 0⟩)
      E₂ encRatCF :=
    listGetDWithInput
      (encBIRCHUCPInput_cfs_polyTime ((fst _ _).comp ((fst _ _).comp (fst _ _))))
      (snd _ _) ⟨0, [], 0⟩
  have hsame : ComputableInPolyTime
      (fun u : ((BIRCHUCPInput × List ℕ) × ℕ) × ℕ ↦ decide (u.1.1.2.getD u.2 0 = u.1.2))
      E₂ encBool :=
    decide_eq'
      (listGetDWithInput ((snd _ _).comp ((fst _ _).comp (fst _ _))) (snd _ _) 0)
      (unary_to_binary.comp ((snd _ _).comp (fst _ _)))
  have hterm : ComputableInPolyTime
      (fun u : ((BIRCHUCPInput × List ℕ) × ℕ) × ℕ ↦
        if decide (u.1.1.2.getD u.2 0 = u.1.2) then (ratCFCount u.1.1.1.cfs u.2 : ℚ) else 0)
      E₂ encRat :=
    ite' hsame (rat_natCast.comp (encRatCF_count_polyTime hcf)) (const 0)
  unfold birchClusterNCode
  exact computableInPolyTime_rat_listSum'
    (mapWithInput (ComputableInPolyTime.range.comp hx₁) hterm)

private theorem computableInPolyTime_birchClusterSSCode :
    ComputableInPolyTime birchClusterSSCode
      (encPair (encPair encBIRCHUCPInput (encList encNat)) encUnary) encRat := by
  let E₁ := encPair (encPair encBIRCHUCPInput (encList encNat)) encUnary
  have hx₁ := encBIRCHUCPInput_M_polyTime ((fst _ _).comp (fst _ _ : ComputableInPolyTime _ E₁ _))
  let E₂ := encPair E₁ encUnary
  have hcf : ComputableInPolyTime
      (fun u : ((BIRCHUCPInput × List ℕ) × ℕ) × ℕ ↦ u.1.1.1.cfs.getD u.2 ⟨0, [], 0⟩)
      E₂ encRatCF :=
    listGetDWithInput
      (encBIRCHUCPInput_cfs_polyTime ((fst _ _).comp ((fst _ _).comp (fst _ _))))
      (snd _ _) ⟨0, [], 0⟩
  have hsame : ComputableInPolyTime
      (fun u : ((BIRCHUCPInput × List ℕ) × ℕ) × ℕ ↦ decide (u.1.1.2.getD u.2 0 = u.1.2))
      E₂ encBool :=
    decide_eq'
      (listGetDWithInput ((snd _ _).comp ((fst _ _).comp (fst _ _))) (snd _ _) 0)
      (unary_to_binary.comp ((snd _ _).comp (fst _ _)))
  have hterm : ComputableInPolyTime
      (fun u : ((BIRCHUCPInput × List ℕ) × ℕ) × ℕ ↦
        if decide (u.1.1.2.getD u.2 0 = u.1.2) then ratCFSS u.1.1.1.cfs u.2 else 0)
      E₂ encRat :=
    ite' hsame (encRatCF_squaredSum_polyTime hcf) (const 0)
  unfold birchClusterSSCode
  exact computableInPolyTime_rat_listSum'
    (mapWithInput (ComputableInPolyTime.range.comp hx₁) hterm)

private theorem computableInPolyTime_birchClusterCoordSumCode :
    ComputableInPolyTime birchClusterCoordSumCode
      (encPair (encPair (encPair encBIRCHUCPInput (encList encNat)) encUnary) encUnary) encRat := by
  let E₁ := encPair (encPair encBIRCHUCPInput (encList encNat)) encUnary
  let E₂ := encPair E₁ encUnary
  have hx₂ := encBIRCHUCPInput_M_polyTime
    ((fst _ _).comp ((fst _ _).comp (fst _ _ : ComputableInPolyTime _ E₂ _)))
  let E₃ := encPair E₂ encUnary
  have hcf : ComputableInPolyTime
      (fun u : (((BIRCHUCPInput × List ℕ) × ℕ) × ℕ) × ℕ ↦ u.1.1.1.1.cfs.getD u.2 ⟨0, [], 0⟩)
      E₃ encRatCF :=
    listGetDWithInput
      (encBIRCHUCPInput_cfs_polyTime ((fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))))
      (snd _ _) ⟨0, [], 0⟩
  have hls : ComputableInPolyTime
      (fun u : (((BIRCHUCPInput × List ℕ) × ℕ) × ℕ) × ℕ ↦ ratCFLS u.1.1.1.1.cfs u.2 u.1.2)
      E₃ encRat :=
    listGetDWithInput (encRatCF_linearSum_polyTime hcf) ((snd _ _).comp (fst _ _)) (0 : ℚ)
  have hsame : ComputableInPolyTime
      (fun u : (((BIRCHUCPInput × List ℕ) × ℕ) × ℕ) × ℕ ↦
        decide (u.1.1.1.2.getD u.2 0 = u.1.1.2))
      E₃ encBool :=
    decide_eq'
      (listGetDWithInput ((snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))) (snd _ _) 0)
      (unary_to_binary.comp ((snd _ _).comp ((fst _ _).comp (fst _ _))))
  have hterm : ComputableInPolyTime
      (fun u : (((BIRCHUCPInput × List ℕ) × ℕ) × ℕ) × ℕ ↦
        if decide (u.1.1.1.2.getD u.2 0 = u.1.1.2) then ratCFLS u.1.1.1.1.cfs u.2 u.1.2 else 0)
      E₃ encRat :=
    ite' hsame hls (const 0)
  unfold birchClusterCoordSumCode
  exact computableInPolyTime_rat_listSum'
    (mapWithInput (ComputableInPolyTime.range.comp hx₂) hterm)

private theorem computableInPolyTime_birchClusterLSSqCode :
    ComputableInPolyTime birchClusterLSSqCode
      (encPair (encPair encBIRCHUCPInput (encList encNat)) encUnary) encRat := by
  let E₁ := encPair (encPair encBIRCHUCPInput (encList encNat)) encUnary
  have hp₁ := encBIRCHUCPInput_p_polyTime ((fst _ _).comp (fst _ _ : ComputableInPolyTime _ E₁ _))
  have hsq : ComputableInPolyTime
      (fun t : ((BIRCHUCPInput × List ℕ) × ℕ) × ℕ ↦
        birchClusterCoordSumCode (t.1, t.2) * birchClusterCoordSumCode (t.1, t.2))
      (encPair E₁ encUnary) encRat :=
    rat_mul' computableInPolyTime_birchClusterCoordSumCode
      computableInPolyTime_birchClusterCoordSumCode
  unfold birchClusterLSSqCode
  exact computableInPolyTime_rat_listSum'
    (mapWithInput (ComputableInPolyTime.range.comp hp₁) hsq)

private theorem computableInPolyTime_birchCostEvalCode :
    ComputableInPolyTime birchCostEvalCode
      (encPair encBIRCHUCPInput (encList encNat)) encRat := by
  let E := encPair encBIRCHUCPInput (encList encNat)
  have hx : ComputableInPolyTime (fun q : BIRCHUCPInput × List ℕ ↦ q.1) E encBIRCHUCPInput :=
    fst _ _
  have hM := encBIRCHUCPInput_M_polyTime hx
  have hk := encBIRCHUCPInput_k_polyTime hx
  have hfilt : ComputableInPolyTime
      (fun r : (BIRCHUCPInput × List ℕ) × ℕ ↦ decide (r.2 < r.1.1.k))
      (encPair E encUnary) encBool :=
    binary_lt' (unary_to_binary.comp (snd _ _)) (hk.comp (fst _ _))
  have hclusters : ComputableInPolyTime
      (fun q : BIRCHUCPInput × List ℕ ↦
        (List.range q.1.M).filter fun a ↦ decide (a < q.1.k))
      E (encList encUnary) :=
    filterWithInput (ComputableInPolyTime.range.comp hM) hfilt
  have hcl : ComputableInPolyTime
      (fun s : (BIRCHUCPInput × List ℕ) × ℕ ↦ birchClusterEvalCode s.1.1 s.1.2 s.2)
      (encPair E encUnary) encRat :=
    rat_sub' computableInPolyTime_birchClusterSSCode
      (rat_div' computableInPolyTime_birchClusterLSSqCode
        computableInPolyTime_birchClusterNCode)
  unfold birchCostEvalCode
  exact computableInPolyTime_rat_listSum' (mapWithInput hclusters hcl)

private lemma birchCostEvalCode_eq (x : BIRCHUCPInput) (assign : List ℕ)
    (h : IsValidKAssign x.M x.k assign) :
    birchCostEvalCode (x, assign) = birchRatPartitionCost x.M x.p x.cfs (partitionOfAssign h) := by
  let clOf (a : ℕ) : Finset (Fin x.M) := univ.filter fun r : Fin x.M ↦ assign.getD r.1 0 = a
  have hcl_eval : ∀ a : ℕ, birchClusterEvalCode x assign a =
    birchRatClusterCost x.p x.cfs (clOf a) := by
    intro a
    unfold birchClusterEvalCode birchClusterSSCode birchClusterLSSqCode
      birchClusterCoordSumCode birchClusterNCode birchRatClusterCost
    dsimp only
    have hsum_filt : ∀ f : ℕ → ℚ,
        ((List.range x.M).map fun r ↦ if decide (assign.getD r 0 = a) then f r else 0).sum =
          ∑ r ∈ clOf a, f r.1 := by
      intro f
      rw [sum_map_range_rat_sb, ← Fin.sum_univ_eq_sum_range, sum_filter]
      exact sum_congr rfl fun r _ ↦ by simp
    have hN : ((List.range x.M).map fun r ↦
        if decide (assign.getD r 0 = a) then (ratCFCount x.cfs r : ℚ) else 0).sum =
        ((∑ r ∈ clOf a, ratCFCount x.cfs r.1 : ℕ) : ℚ) := by
      rw [hsum_filt, Nat.cast_sum]
    have hSS : ((List.range x.M).map fun r ↦
        if decide (assign.getD r 0 = a) then ratCFSS x.cfs r else 0).sum =
        ∑ r ∈ clOf a, ratCFSS x.cfs r.1 := hsum_filt _
    have hLS : ((List.range x.p).map fun d ↦
        let s := ((List.range x.M).map fun r ↦
          if decide (assign.getD r 0 = a) then ratCFLS x.cfs r d else 0).sum
        s * s).sum =
        ∑ d ∈ Finset.range x.p, (∑ r ∈ clOf a, ratCFLS x.cfs r.1 d) ^ 2 := by
      rw [sum_map_range_rat_sb]
      refine sum_congr rfl fun d _ ↦ ?_
      dsimp only
      rw [hsum_filt (fun r ↦ ratCFLS x.cfs r d), sq]
    rw [hN, hSS, hLS]
  unfold birchCostEvalCode birchRatPartitionCost
  have hfilt_range : ((List.range x.M).filter fun a ↦ decide (a < x.k)) = List.range x.k := by
    have hsub : x.M = x.k + (x.M - x.k) := (Nat.add_sub_of_le h.2.1).symm
    rw [hsub, List.range_add, List.filter_append]
    have h1 : ((List.range x.k).filter fun a ↦ decide (a < x.k)) = List.range x.k :=
      List.filter_eq_self.mpr fun a ha ↦ decide_eq_true (List.mem_range.mp ha)
    have h2 : (((List.range (x.M - x.k)).map (x.k + ·)).filter fun a ↦ decide (a < x.k)) = [] :=
      List.filter_eq_nil_iff.mpr fun a ha ↦ by
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
        simp
    rw [h1, h2, List.append_nil]
  rw [hfilt_range, sum_map_range_rat_sb, partitionOfAssign_parts]
  have hinj : Set.InjOn clOf (Finset.range x.k : Set ℕ) := by
    intro a₁ ha₁ a₂ _ hEq
    obtain ⟨i, hi, heq1⟩ := h.2.2.2.2 a₁ (Finset.mem_range.mp ha₁)
    have hm1 : (⟨i, hi⟩ : Fin x.M) ∈ clOf a₁ := mem_filter.mpr ⟨mem_univ _, heq1⟩
    have hm2 : (⟨i, hi⟩ : Fin x.M) ∈ clOf a₂ := hEq ▸ hm1
    exact heq1.symm.trans (mem_filter.mp hm2).2
  rw [sum_image hinj]
  exact sum_congr rfl fun a _ ↦ hcl_eval a

private noncomputable def birchWitnessPoly : Polynomial ℕ :=
  Polynomial.X * (2 * Polynomial.X + 1) + 5

/-- `BIRCHUCPDecision` belongs to `NP` (`main.tex:1118`). -/
theorem birchUCPDecision_mem_NP : BIRCHUCPDecision ∈ NP encBIRCHUCPInput := by
  let E := encPair encBIRCHUCPInput (encList encNat)
  let check (q : BIRCHUCPInput × List ℕ) : Bool :=
    ((List.range q.1.M).all fun r ↦ decide (1 ≤ ratCFCount q.1.cfs r)) &&
    isValidKAssignBool q.1.M q.1.k q.2 &&
    decide (q.1.threshold ≤ - birchCostEvalCode q)
  have hx : ComputableInPolyTime (fun q : BIRCHUCPInput × List ℕ ↦ q.1) E encBIRCHUCPInput :=
    fst _ _
  have hM := encBIRCHUCPInput_M_polyTime hx
  have hcfs := encBIRCHUCPInput_cfs_polyTime hx
  have hk := encBIRCHUCPInput_k_polyTime hx
  have hT := encBIRCHUCPInput_threshold_polyTime hx
  have hasg : ComputableInPolyTime (fun q : BIRCHUCPInput × List ℕ ↦ q.2) E (encList encNat) :=
    snd _ _
  have hpos_chk : ComputableInPolyTime
      (fun q : BIRCHUCPInput × List ℕ ↦
        (List.range q.1.M).all fun r ↦ decide (1 ≤ ratCFCount q.1.cfs r))
      E encBool :=
    allWithInput (ComputableInPolyTime.range.comp hM)
      (binary_le' (const 1)
        (encRatCF_count_polyTime
          (listGetDWithInput (hcfs.comp (fst _ _)) (snd _ _) ⟨0, [], 0⟩)))
  have hcheck : ComputableInPolyTime check E encBool :=
    bool_and'
      (bool_and' hpos_chk (computableInPolyTime_isValidKAssignBool.comp ((hM.prod hk).prod hasg)))
      (rat_le' hT (rat_neg' computableInPolyTime_birchCostEvalCode))
  refine mem_NP_of_check (p := birchWitnessPoly) (.list .nat) hcheck ?_ ?_
  · intro x assign hchk
    dsimp only [check] at hchk
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range,
      isValidKAssignBool_eq_true_iff, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hpos, hval⟩, hge⟩
    rw [birchCostEvalCode_eq x assign hval] at hge
    exact ⟨fun r ↦ hpos r.1 r.2, hval.1, hval.2.1, partitionOfAssign hval,
      partitionOfAssign_mem_kPartitions hval, hge⟩
  · rintro x ⟨hpos, hk1, hkle, P, hPk, hge⟩
    obtain ⟨assign, hval, hPeq⟩ := exists_assign_of_mem_kPartitions hk1 hPk
    refine ⟨assign, ?_, ?_⟩
    · dsimp only [check]
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range,
        isValidKAssignBool_eq_true_iff, decide_eq_true_eq]
      rw [birchCostEvalCode_eq x assign hval, hPeq]
      exact ⟨⟨fun r hr ↦ hpos ⟨r, hr⟩, hval⟩, hge⟩
    · set L := (encBIRCHUCPInput x).length
      have hML : x.M ≤ L := by
        simpa only [encUnary_apply, List.length_replicate] using encBIRCHUCPInput_M_length_le x
      have hpoly : birchWitnessPoly.eval L = L * (2 * L + 1) + 5 := by simp [birchWitnessPoly]
      rw [hpoly]
      have h1 : (encList encNat assign).length ≤ assign.length * (2 * L + 1) := by
        refine length_encList_le encNat assign (b := L) fun v hv ↦ ?_
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hv
        have hlt_M : idx < x.M := hval.2.2.1 ▸ hidx
        have hgetD : assign.getD idx 0 = assign[idx] := List.getD_eq_getElem assign 0 hidx
        have hv_lt : assign[idx] < x.M := (hgetD ▸ hval.2.2.2.1 idx hlt_M).trans_le hkle
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact Nat.size_le.mpr (hv_lt.trans_le (hML.trans Nat.lt_two_pow_self.le))
      rw [hval.2.2.1] at h1
      nlinarith

/-- **Proposition 4.15 (`prop:birch:ucp_fixed`, `main.tex:1112`) — UCP Specialization for BIRCH
Final-Stage Optimization**: maximizing `uBirch` over `kPartitions (Fin M) k` is equivalent to
minimizing `birchRatPartitionCost`, and `BIRCHUCPDecision ∈ NP` (per `main.tex:1110`, `uBirch` keeps
the `U(Π; d)` signature while evaluating directly from CF statistics). -/
theorem birch_ucp_specialization {M p k : ℕ} (cfs : List RatCF) (dist : Fin M → Fin M → ℚ)
    (hk1 : 1 ≤ k) (hkle : k ≤ Fintype.card (Fin M)) :
    (∀ B : ℚ, (-B ≤ optUCP dist k (uBirch M p cfs) hk1 hkle ↔
      ∃ P ∈ kPartitions (Fin M) k, birchRatPartitionCost M p cfs P ≤ B)) ∧
    BIRCHUCPDecision ∈ NP encBIRCHUCPInput := by
  refine ⟨fun B ↦ ?_, birchUCPDecision_mem_NP⟩
  rw [le_optUCP_iff]
  refine exists_congr fun P ↦ and_congr_right fun _ ↦ ?_
  unfold uBirch
  exact neg_le_neg_iff

/-- Exact `optUCP` threshold equivalence for `BIRCHUCPDecision` (`main.tex:1110–1125`). -/
theorem mem_birchUCPDecision_iff_le_optUCP (x : BIRCHUCPInput)
    (hk1 : 1 ≤ x.k) (hkle : x.k ≤ x.M) (dist : Fin x.M → Fin x.M → ℚ) :
    x ∈ BIRCHUCPDecision ↔
      (∀ r : Fin x.M, 1 ≤ ratCFCount x.cfs r.1) ∧
      x.threshold ≤ optUCP dist x.k (uBirch x.M x.p x.cfs) hk1
        (by simpa [Fintype.card_fin] using hkle) := by
  unfold BIRCHUCPDecision
  dsimp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hcnt, _, _, P, hPk, hge⟩
    refine ⟨hcnt, ?_⟩
    rw [le_optUCP_iff]
    exact ⟨P, hPk, by simpa [uBirch] using hge⟩
  · rintro ⟨hcnt, hopt⟩
    rw [le_optUCP_iff] at hopt
    obtain ⟨P, hPk, hge⟩ := hopt
    exact ⟨hcnt, hk1, hkle, P, hPk, by simpa [uBirch] using hge⟩

/-- Singleton CF list constructed from an `n × d` point matrix (`main.tex:1135`):
`CF_r = (1, x_r, ‖x_r‖₂²)`. -/
def singletonRatCFs (n d : ℕ) (points : List (List ℚ)) : List RatCF :=
  (List.range n).map fun r ↦
    ⟨1, (List.range d).map fun c ↦ pointCoord points r c,
     ((List.range d).map fun c ↦ pointCoord points r c * pointCoord points r c).sum⟩

/-- On singleton CF triples `(1, x_r, ‖x_r‖₂²)`, `birchRatPartitionCost` coincides identically with
the standard Euclidean `k`-means objective `kmeansCost` (`main.tex:1142–1146`). -/
theorem birchRatPartitionCost_singleton_eq_kmeansCost (n d : ℕ) (points : List (List ℚ))
    (P : Finpartition (univ : Finset (Fin n))) :
    birchRatPartitionCost n d (singletonRatCFs n d points) P =
      kmeansCost n d points P := by
  unfold birchRatPartitionCost
  rw [kmeansCost_eq_sum_parts]
  refine sum_congr rfl fun C hCP ↦ ?_
  rw [kmeansClusterCost_eq_sum_sq_sub d points (P.nonempty_of_mem_parts hCP)]
  unfold birchRatClusterCost singletonRatCFs
  have hcnt : ∀ r : Fin n, ratCFCount (singletonRatCFs n d points) r.1 = 1 := by
    intro r
    unfold ratCFCount singletonRatCFs
    simp [List.getD_eq_getElem?_getD, r.2]
  have hls : ∀ (r : Fin n) (c : ℕ), c < d →
      ratCFLS (singletonRatCFs n d points) r.1 c = pointCoord points r.1 c := by
    intro r c hc
    unfold ratCFLS singletonRatCFs
    simp [List.getD_eq_getElem?_getD, r.2, hc]
  have hss : ∀ r : Fin n,
      ratCFSS (singletonRatCFs n d points) r.1 =
        ∑ c ∈ Finset.range d, (pointCoord points r.1 c) ^ 2 := by
    intro r
    unfold ratCFSS singletonRatCFs
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range r.2,
      Option.map_some, Option.getD_some]
    rw [sum_map_range_rat_sb]
    exact sum_congr rfl fun c _ ↦ (sq _).symm
  have hsum_cnt : (∑ r ∈ C, ratCFCount (singletonRatCFs n d points) r.1) = C.card := by
    rw [sum_congr rfl fun r _ ↦ hcnt r]
    simp
  have hsum_ss : (∑ r ∈ C, ratCFSS (singletonRatCFs n d points) r.1) =
      ∑ r ∈ C, ∑ c ∈ Finset.range d, (pointCoord points r.1 c) ^ 2 :=
    sum_congr rfl fun r _ ↦ hss r
  have hsum_ls : ∑ c ∈ Finset.range d, (∑ r ∈ C, ratCFLS (singletonRatCFs n d points) r.1 c) ^ 2 =
      ∑ c ∈ Finset.range d, (∑ r ∈ C, pointCoord points r.1 c) ^ 2 := by
    refine sum_congr rfl fun c hc ↦ ?_
    congr 1
    exact sum_congr rfl fun r _ ↦ hls r c (Finset.mem_range.mp hc)
  change (∑ r ∈ C, ratCFSS (singletonRatCFs n d points) r.1) -
      (∑ c ∈ Finset.range d, (∑ r ∈ C, ratCFLS (singletonRatCFs n d points) r.1 c) ^ 2) /
        ((∑ r ∈ C, ratCFCount (singletonRatCFs n d points) r.1 : ℕ) : ℚ) = _
  rw [hsum_cnt, hsum_ss, hsum_ls]

private def yesBIRCH : BIRCHUCPInput :=
  ⟨1, 1, [⟨1, [0], 0⟩], 1, 0⟩

private def noBIRCH : BIRCHUCPInput :=
  ⟨1, 1, [⟨1, [0], 0⟩], 1, 1⟩

private lemma yesBIRCH_mem : yesBIRCH ∈ BIRCHUCPDecision := by
  unfold BIRCHUCPDecision yesBIRCH
  dsimp only [Set.mem_ofPred_eq]
  obtain ⟨P, hPk⟩ := (nonempty_kPartitions_iff (V := Fin 1) (k := 1)).mpr
    (Or.inr ⟨by decide, by decide⟩)
  refine ⟨fun r ↦ by fin_cases r; decide, by decide, by decide, P, hPk, ?_⟩
  have h1 : singletonRatCFs 1 1 [[0]] = [⟨1, [0], 0⟩] := by simp [singletonRatCFs]
  rw [← h1, birchRatPartitionCost_singleton_eq_kmeansCost]
  have hcard1 : P.parts.card = 1 := mem_kPartitions_iff.mp hPk
  obtain ⟨C, hC_eq⟩ := card_eq_one.mp hcard1
  have h0 : kmeansCost 1 1 [[0]] P = 0 := by
    rw [kmeansCost_eq_sum_parts, hC_eq, sum_singleton, kmeansClusterCost_eq_sum_sq_centroid]
    refine sum_eq_zero fun i _ ↦ ?_
    rw [Finset.sum_range_one, centroidCoord_eq_sum_div]
    simp [Fin.eq_zero]
  rw [h0]
  norm_num

private lemma noBIRCH_notMem : noBIRCH ∉ BIRCHUCPDecision := by
  unfold BIRCHUCPDecision noBIRCH
  dsimp only [Set.mem_ofPred_eq]
  rintro ⟨_, _, _, P, _, hge⟩
  have h1 : singletonRatCFs 1 1 [[0]] = [⟨1, [0], 0⟩] := by simp [singletonRatCFs]
  rw [← h1, birchRatPartitionCost_singleton_eq_kmeansCost] at hge
  have hnn := kmeansCost_nonneg 1 1 [[0]] P
  linarith

/-- Polynomial-time reduction from `EuclideanKMeans` to `BIRCHUCPDecision` (`main.tex:1129–1158`).
-/
def fromEuclideanKMeansToBIRCH (x : EuclideanKMeansInstance) : BIRCHUCPInput :=
  if decide (x.n = 0) then
    if decide (x.k = 0) && decide (0 ≤ x.bound) then yesBIRCH else noBIRCH
  else if decide (1 ≤ x.k) && decide (x.k ≤ x.n) then
    ⟨x.n, x.d, singletonRatCFs x.n x.d x.points, x.k, - x.bound⟩
  else noBIRCH

theorem computableInPolyTime_fromEuclideanKMeansToBIRCH :
    ComputableInPolyTime fromEuclideanKMeansToBIRCH encEuclideanKMeans encBIRCHUCPInput := by
  have hn : ComputableInPolyTime EuclideanKMeansInstance.n encEuclideanKMeans encUnary :=
    by fun_prop
  have hn_bin := unary_to_binary.comp hn
  have hd : ComputableInPolyTime EuclideanKMeansInstance.d encEuclideanKMeans encUnary :=
    by fun_prop
  have hpts : ComputableInPolyTime EuclideanKMeansInstance.points
      encEuclideanKMeans (encList (encList encRat)) := by fun_prop
  have hk : ComputableInPolyTime EuclideanKMeansInstance.k encEuclideanKMeans encNat :=
    by fun_prop
  have hB : ComputableInPolyTime EuclideanKMeansInstance.bound encEuclideanKMeans encRat :=
    by fun_prop
  have hcfs : ComputableInPolyTime
      (fun x : EuclideanKMeansInstance ↦ singletonRatCFs x.n x.d x.points)
      encEuclideanKMeans (encList encRatCF) := by
    unfold singletonRatCFs
    refine mapWithInput (ComputableInPolyTime.range.comp hn) ?_
    let E₁ := encPair encEuclideanKMeans encUnary
    have hx₁ : ComputableInPolyTime (fun q : EuclideanKMeansInstance × ℕ ↦ q.1)
        E₁ encEuclideanKMeans := fst _ _
    have hr₁ : ComputableInPolyTime (fun q : EuclideanKMeansInstance × ℕ ↦ q.2)
        E₁ encUnary := snd _ _
    let E₂ := encPair E₁ encUnary
    have hcoord₂ : ComputableInPolyTime
        (fun p : (EuclideanKMeansInstance × ℕ) × ℕ ↦ pointCoord p.1.1.points p.1.2 p.2)
        E₂ encRat :=
      computableInPolyTime_pointCoord_unary
        (hpts.comp (hx₁.comp (fst _ _))) (hr₁.comp (fst _ _)) (snd _ _)
    have hsq₂ : ComputableInPolyTime
        (fun p : (EuclideanKMeansInstance × ℕ) × ℕ ↦
          pointCoord p.1.1.points p.1.2 p.2 * pointCoord p.1.1.points p.1.2 p.2)
        E₂ encRat :=
      rat_mul' hcoord₂ hcoord₂
    have hls : ComputableInPolyTime
        (fun q : EuclideanKMeansInstance × ℕ ↦
          (List.range q.1.d).map fun c ↦ pointCoord q.1.points q.2 c)
        E₁ (encList encRat) :=
      mapWithInput (ComputableInPolyTime.range.comp (hd.comp hx₁)) hcoord₂
    have hss_list : ComputableInPolyTime
        (fun q : EuclideanKMeansInstance × ℕ ↦
          (List.range q.1.d).map fun c ↦
            pointCoord q.1.points q.2 c * pointCoord q.1.points q.2 c)
        E₁ (encList encRat) :=
      mapWithInput (ComputableInPolyTime.range.comp (hd.comp hx₁)) hsq₂
    have hss := computableInPolyTime_rat_listSum' hss_list
    exact encRatCF_mk_polyTime (const 1) hls hss
  unfold fromEuclideanKMeansToBIRCH
  exact ite' (decide_eq' hn (const 0))
    (ite' (bool_and' (decide_eq' hk (const 0)) (rat_le' (const 0) hB))
      (const yesBIRCH) (const noBIRCH))
    (ite' (bool_and' (binary_le' (const 1) hk) (binary_le' hk hn_bin))
      (encBIRCHUCPInput_mk_polyTime hn hd hcfs hk (rat_neg' hB))
      (const noBIRCH))

/-- `EuclideanKMeans` reduces in polynomial time to `BIRCHUCPDecision`. -/
theorem polyTimeReducible_EuclideanKMeans_BIRCHUCPDecision :
    PolyTimeReducible encEuclideanKMeans encBIRCHUCPInput EuclideanKMeans BIRCHUCPDecision := by
  refine ⟨fromEuclideanKMeansToBIRCH, computableInPolyTime_fromEuclideanKMeansToBIRCH, fun x ↦ ?_⟩
  unfold fromEuclideanKMeansToBIRCH
  by_cases hn0 : x.n = 0
  · simp only [decide_eq_true hn0, ↓reduceIte]
    by_cases hkB : x.k = 0 ∧ 0 ≤ x.bound
    · have hb : (decide (x.k = 0) && decide (0 ≤ x.bound)) = true := by simp [hkB.1, hkB.2]
      rw [hb, eval_ite_pos rfl]
      refine ⟨fun _ ↦ yesBIRCH_mem, fun _ ↦ ?_⟩
      have huniv : (univ : Finset (Fin x.n)) = ⊥ :=
        card_eq_zero.mp (by rw [card_univ, Fintype.card_fin, hn0])
      let P : Finpartition (univ : Finset (Fin x.n)) :=
        (Finpartition.empty (Finset (Fin x.n))).copy huniv.symm
      have hP0 : P.parts = ∅ := rfl
      refine ⟨P, by rw [hP0, card_empty, hkB.1], ?_⟩
      rw [kmeansCost_eq_sum_parts, hP0, sum_empty]
      exact hkB.2
    · have hb : (decide (x.k = 0) && decide (0 ≤ x.bound)) = false := by
        rw [Bool.eq_false_iff]; intro ht
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
        exact hkB ht
      rw [hb, eval_ite_neg Bool.false_ne_true]
      refine ⟨fun ⟨P, hPcard, hcost⟩ ↦ ?_, fun h ↦ (noBIRCH_notMem h).elim⟩
      have hne_parts : P.parts = ∅ := by
        by_contra hne
        obtain ⟨C, hC⟩ := nonempty_iff_ne_empty.mpr hne
        obtain ⟨i, _⟩ := P.nonempty_of_mem_parts hC
        exact Fin.elim0 (hn0 ▸ i)
      have hk0 : x.k = 0 := by rw [← hPcard, hne_parts, card_empty]
      have h0le : 0 ≤ x.bound := (kmeansCost_nonneg x.n x.d x.points P).trans hcost
      exact (hkB ⟨hk0, h0le⟩).elim
  · simp only [decide_eq_false hn0, Bool.false_eq_true, ↓reduceIte]
    by_cases hkrange : 1 ≤ x.k ∧ x.k ≤ x.n
    · have hb : (decide (1 ≤ x.k) && decide (x.k ≤ x.n)) = true := by
        simp [hkrange.1, hkrange.2]
      rw [hb, eval_ite_pos rfl, mem_euclideanKMeans_iff]
      unfold BIRCHUCPDecision
      dsimp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨P, hPcard, hcost⟩
        refine ⟨fun r ↦ ?_, hkrange.1, hkrange.2, P, mem_kPartitions_iff.mpr hPcard, ?_⟩
        · unfold ratCFCount singletonRatCFs
          simp [List.getD_eq_getElem?_getD, r.2]
        · rw [birchRatPartitionCost_singleton_eq_kmeansCost]
          exact neg_le_neg hcost
      · rintro ⟨_, _, _, P, hPk, hge⟩
        rw [birchRatPartitionCost_singleton_eq_kmeansCost] at hge
        exact ⟨P, mem_kPartitions_iff.mp hPk, neg_le_neg_iff.mp hge⟩
    · have hb : (decide (1 ≤ x.k) && decide (x.k ≤ x.n)) = false := by
        rw [Bool.eq_false_iff]; intro ht
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
        exact hkrange ht
      rw [hb, eval_ite_neg Bool.false_ne_true]
      refine ⟨fun ⟨P, hPcard, _⟩ ↦ ?_, fun h ↦ (noBIRCH_notMem h).elim⟩
      have hne_k : (kPartitions (Fin x.n) x.k).Nonempty := ⟨P, mem_kPartitions_iff.mpr hPcard⟩
      rcases nonempty_kPartitions_iff.mp hne_k with ⟨_, hcard0⟩ | ⟨hk1, hkle⟩
      · rw [Fintype.card_fin] at hcard0
        exact (hn0 hcard0).elim
      · rw [Fintype.card_fin] at hkle
        exact (hkrange ⟨hk1, hkle⟩).elim

/-- **Theorem 4.16 (`thm:birch:nphard_fixed`, `main.tex:1123`) — NP-Hardness and NP-Completeness of
Optimal BIRCH Final-Stage Clustering**: `BIRCHUCPDecision` is `NP`-hard and `NP`-complete. -/
theorem birchUCPDecision_npHard : NPHard encBIRCHUCPInput BIRCHUCPDecision :=
  EuclideanKMeans_npHard.trans polyTimeReducible_EuclideanKMeans_BIRCHUCPDecision

theorem birchUCPDecision_npComplete : NPComplete encBIRCHUCPInput BIRCHUCPDecision :=
  ⟨birchUCPDecision_mem_NP, birchUCPDecision_npHard⟩

end Papers.arxiv_2603_00210
