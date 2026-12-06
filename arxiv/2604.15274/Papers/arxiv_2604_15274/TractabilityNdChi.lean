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

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2604_15274.TractabilityNdChiCore

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# FPT Algorithm Parameterized by Neighborhood Diversity plus Chromatic Number (`arXiv:2604.15274`)

This module proves **Claim 30 (`\label{claim:mis0-bound}`)**, the polynomial-time certificates for
the padded branching procedure of `TractabilityNdChiCore`, and **Theorem 24
(`\label{thm:fpt-ndu-chrom}`, `paper.tex:1042–1070`)** of Antonio Lauerbach, Konstanty
Junosza-Szaniawski, Marie Diana Sieper, and Alexander Wolff, *"The Parameterized Complexity of
Coloring Mixed Graphs"* (`arXiv:2604.15274`), under standard Lean axioms.

## Main results

* `Papers.«arxiv-2604.15274».claim_mis0_bound`: Claim 30 (`paper.tex:1064–1067`).
* `Papers.«arxiv-2604.15274».mixedColoring_fpt_nd_colors`: `MixedColoring ∈ FPT (nd + k)`.
* `Papers.«arxiv-2604.15274».thm_fpt_ndu_chrom`: Theorem 24 — `MixedColoring ∈ FPT (nd + χ)`.
-/

public section

namespace Papers.arxiv_2604_15274

open Cslib.Complexity PaperLib Turing.MultiTapeTM

/-! ### 1. Claim 30 (`\label{claim:mis0-bound}`) -/

private theorem card_le_cliqueNum_of_isClique {V : Type*} [Finite V] {H : SimpleGraph V}
    {S : Finset V} (hS : H.IsClique (S : Set V)) : S.card ≤ H.cliqueNum := by
  let _ : Fintype V := Fintype.ofFinite V
  have hbdd : BddAbove {n : ℕ | ∃ t : Finset V, H.IsNClique n t} :=
    ⟨Fintype.card V, fun _ ⟨t, _, ht⟩ ↦ ht ▸ Finset.card_le_univ t⟩
  exact le_csSup hbdd ⟨S, hS, rfl⟩

private theorem one_le_cliqueNum_of_nonempty {V : Type*} [Finite V] [Nonempty V]
    (H : SimpleGraph V) : 1 ≤ H.cliqueNum := by
  let v₀ : V := Classical.arbitrary V
  simpa using card_le_cliqueNum_of_isClique (H := H) (S := {v₀})
    (by simp [SimpleGraph.isClique_iff])

/-- **Claim 30 (`\label{claim:mis0-bound}`, `paper.tex:1064–1067, 1521–1525`)**:
For every nonempty finite acyclic mixed graph `G`, the number of maximal independent sets in the
subgraph induced by the vertices of inrank `0` is at most `(ω(G) + 1) ^ nd(G)`. -/
theorem claim_mis0_bound {V : Type*} [Finite V] [Nonempty V] (G : MixedGraph V) :
    Nat.card {I : Set V // IsMaximalIndepSetIn G (G.layer 0) I} ≤
      (G.underlyingGraph.cliqueNum + 1) ^ G.neighborhoodDiversity := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let H := G.underlyingGraph
  let d := H.neighborhoodDiversity
  let ω := H.cliqueNum
  have hω1 : 1 ≤ ω := one_le_cliqueNum_of_nonempty H
  obtain ⟨P, hP, _⟩ := H.exists_isTwinPartition_neighborhoodDiversity
  let S : Fin d → Set V := fun i ↦ P i ∩ G.layer 0
  let choices (i : Fin d) : Finset (Finset V) :=
    if H.IsClique (P i) then
      insert ∅ ((S i).toFinset.image fun v ↦ ({v} : Finset V))
    else
      {∅, (S i).toFinset}
  have hchoices_card : ∀ i : Fin d, (choices i).card ≤ ω + 1 := by
    intro i
    dsimp only [choices]
    split_ifs with hcl
    · calc (insert ∅ ((S i).toFinset.image fun v ↦ ({v} : Finset V))).card
          ≤ ((S i).toFinset.image fun v ↦ ({v} : Finset V)).card + 1 := Finset.card_insert_le _ _
        _ ≤ (S i).toFinset.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ ≤ (P i).toFinset.card + 1 := Nat.add_le_add_right
              (Finset.card_le_card fun v hv ↦ by
                have hvS : v ∈ P i ∩ G.layer 0 := Set.mem_toFinset.mp hv
                exact Set.mem_toFinset.mpr hvS.1) 1
        _ ≤ ω + 1 := Nat.add_le_add_right
              (card_le_cliqueNum_of_isClique (by simpa using hcl)) 1
    · calc ({∅, (S i).toFinset} : Finset (Finset V)).card ≤ 2 := Finset.card_le_two
        _ ≤ ω + 1 := by omega
  let proj : {I : Set V // IsMaximalIndepSetIn G (G.layer 0) I} →
      (i : Fin d) → {F : Finset V // F ∈ choices i} := fun I i ↦
    ⟨(I.1 ∩ S i).toFinset, by
      dsimp only [choices]
      split_ifs with hcl
      · by_cases hne : (I.1 ∩ S i).Nonempty
        · obtain ⟨u, huI, huS⟩ := hne
          apply Finset.mem_insert_of_mem
          refine Finset.mem_image.mpr ⟨u, Set.mem_toFinset.mpr huS, ?_⟩
          ext w
          simp only [Finset.mem_singleton, Set.mem_toFinset, Set.mem_inter_iff]
          constructor
          · rintro rfl; exact ⟨huI, huS⟩
          · rintro ⟨hwI, hwS⟩
            by_contra hwu
            exact I.2.2.1 hwI huI hwu (hcl hwS.1 huS.1 hwu)
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          simp [hne]
      · have his : H.IsIndepSet (P i) :=
          (hP.isTwinClass i).isClique_or_isIndepSet.resolve_left hcl
        by_cases hne : (I.1 ∩ S i).Nonempty
        · obtain ⟨u, huI, huS⟩ := hne
          apply Finset.mem_insert_of_mem
          rw [Finset.mem_singleton]
          ext w
          simp only [Set.mem_toFinset, Set.mem_inter_iff, and_iff_right_iff_imp]
          intro hwS
          have hJ_sub : insert w I.1 ⊆ G.layer 0 := Set.insert_subset hwS.2 I.2.1
          have hJ_ind : H.IsIndepSet (insert w I.1) := by
            intro a ha b hb hab hadj
            rcases Set.mem_insert_iff.mp ha with rfl | haI <;>
              rcases Set.mem_insert_iff.mp hb with rfl | hbI
            · exact hab rfl
            · have hbP : b ∉ P i := fun hbP ↦ his hwS.1 hbP hab hadj
              have hbu : b ≠ u := fun h ↦ hbP (h ▸ huS.1)
              have hadj' : H.Adj u b :=
                ((hP.isTwinClass i).isModule hbP huS.1 hwS.1).mpr hadj.symm |>.symm
              exact I.2.2.1 huI hbI hbu.symm hadj'
            · have haP : a ∉ P i := fun haP ↦ his haP hwS.1 hab hadj
              have hau : a ≠ u := fun h ↦ haP (h ▸ huS.1)
              have hadj' : H.Adj a u :=
                ((hP.isTwinClass i).isModule haP huS.1 hwS.1).mpr hadj
              exact I.2.2.1 haI huI hau hadj'
            · exact I.2.2.1 haI hbI hab hadj
          have heq := I.2.2.2 (insert w I.1) hJ_sub hJ_ind (Set.subset_insert w I.1)
          rw [← heq]; exact Set.mem_insert w I.1
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          simp [hne]⟩
  have hproj_inj : Function.Injective proj := by
    intro I₁ I₂ heq
    apply Subtype.ext
    ext v
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hP.iUnion_eq_univ.symm ▸ Set.mem_univ v)
    have hi_eq : (I₁.1 ∩ S i).toFinset = (I₂.1 ∩ S i).toFinset :=
      congrArg (fun f ↦ (f i).1) heq
    have hiff : v ∈ (I₁.1 ∩ S i).toFinset ↔ v ∈ (I₂.1 ∩ S i).toFinset := by rw [hi_eq]
    simp only [Set.mem_toFinset, Set.mem_inter_iff, S] at hiff
    exact ⟨fun hv ↦ (hiff.mp ⟨hv, hi, I₁.2.1 hv⟩).1, fun hv ↦ (hiff.mpr ⟨hv, hi, I₂.2.1 hv⟩).1⟩
  rw [Nat.card_eq_fintype_card]
  calc Fintype.card {I : Set V // IsMaximalIndepSetIn G (G.layer 0) I}
      ≤ Fintype.card ((i : Fin d) → {F : Finset V // F ∈ choices i}) :=
        Fintype.card_le_of_injective proj hproj_inj
    _ = ∏ i : Fin d, (choices i).card := by simp [Fintype.card_pi]
    _ ≤ ∏ _i : Fin d, (ω + 1) := Finset.prod_le_prod fun i _ ↦ hchoices_card i
    _ = (ω + 1) ^ d := by simp

/-! ### 2. Polynomial-Time Certificates and Theorem 24 (`\label{thm:fpt-ndu-chrom}`) -/

private theorem length_enc_le_of_mem_encList {α : Type} (enc : α ↪ List Bool)
    (l : List α) (a : α) (ha : a ∈ l) : (enc a).length ≤ (encList enc l).length := by
  induction l with
  | nil => cases ha
  | cons x rest ih =>
    simp only [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.mp ha with rfl | hr
    · omega
    · have := ih hr; omega

private theorem length_encList_le_of_mem_bound {α : Type} (enc : α ↪ List Bool)
    (M : ℕ) (l : List α) (hM : ∀ a ∈ l, (enc a).length ≤ M) :
    (encList enc l).length ≤ l.length * (2 * M + 2) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ha := hM a List.mem_cons_self
    have hr := ih (fun x hx ↦ hM x (List.mem_cons_of_mem _ hx))
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    have hmul : (rest.length + 1) * (2 * M + 2) = rest.length * (2 * M + 2) + (2 * M + 2) := by
      ring
    omega

private theorem length_encList_subset_le (V I : List ℕ) (hsub : ∀ v ∈ I, v ∈ V) :
    (encList encNat I).length ≤ I.length * (2 * (encList encNat V).length + 2) :=
  length_encList_le_of_mem_bound encNat (encList encNat V).length I fun v hv ↦
    length_enc_le_of_mem_encList encNat V v (hsub v hv)

private theorem cubic_bound_aux (L : ℕ) :
    (L + 1) * (2 * (L * (2 * L + 2)) + 2) + 8 ≤ 20 * (L + 1) ^ 3 := by
  have h : (L + 1) * (2 * (L * (2 * L + 2)) + 2) + 8 +
      (16 * L ^ 3 + 52 * L ^ 2 + 54 * L + 10) = 20 * (L + 1) ^ 3 := by ring
  omega

private theorem computableInPolyTime_ndDedup :
    ComputableInPolyTime ndDedup (encList encNat) (encList encNat) := by
  refine ComputableInPolyTime.foldl' (encA := encNat) (encB := encList encNat)
    (encL := encList encNat) ComputableInPolyTime.id' (ComputableInPolyTime.const []) ?_
    (B := fun l ↦ (encList encNat l).length + 4)
    ((ComputableInPolyTime.unary_add' (ComputableInPolyTime.length_bits.comp
      (ComputableInPolyTime.of_eq (f := encList encNat) (encOut := encBits) fun _ ↦ rfl))
      (ComputableInPolyTime.const 4)).polyBounded) ?_
  · have hmem : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ decide (p.2 ∈ p.1))
        (encPair (encList encNat) encNat) encBool :=
      ComputableInPolyTime.decide_mem (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
    have hadd : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ p.1 ++ [p.2])
        (encPair (encList encNat) encNat) (encList encNat) :=
      (ComputableInPolyTime.listAppend encNat).comp
        ((ComputableInPolyTime.fst _ _).prod
          ((ComputableInPolyTime.snd _ _).cons' (ComputableInPolyTime.const [])))
    exact ComputableInPolyTime.ite' hmem (ComputableInPolyTime.fst _ _) hadd
  · intro l i _
    have haux : ∀ (xs acc : List ℕ),
        (encList encNat (xs.foldl (fun a y ↦ if decide (y ∈ a) then a else a ++ [y]) acc)).length ≤
          (encList encNat acc).length + (encList encNat xs).length := by
      intro xs
      induction xs with
      | nil => intro acc; simp
      | cons y rest ih =>
        intro acc
        simp only [List.foldl_cons, encList_cons, List.length_append]
        by_cases hy : y ∈ acc
        · simp only [hy, decide_true, ↓reduceIte]
          have := ih acc; omega
        · simp only [hy, decide_false, Bool.false_eq_true, ↓reduceIte]
          have := ih (acc ++ [y])
          simp only [encList_append, encList_cons, encList_nil, List.length_append,
            List.length_nil] at this
          omega
    have h1 := haux (l.take i) []
    have htake : (encList encNat (l.take i)).length ≤ (encList encNat l).length := by
      have hsplit := congrArg (fun xs ↦ (encList encNat xs).length) (List.take_append_drop i l)
      rw [encList_append, List.length_append] at hsplit
      omega
    simp only [encList_nil, List.length_nil, zero_add] at h1
    omega

private theorem computableInPolyTime_uAdjBool :
    ComputableInPolyTime (fun p : (MixedGraphInstance × ℕ) × ℕ ↦ uAdjBool p.1.1 p.1.2 p.2)
      (encPair (encPair encMixedGraphInstance encNat) encNat) encBool :=
  (show ComputableInPolyTime
      (fun p : (MixedGraphInstance × ℕ) × ℕ ↦
        decide (p.1.2 ≠ p.2) &&
          (decide ((p.1.2, p.2) ∈ p.1.1.edges) || decide ((p.2, p.1.2) ∈ p.1.1.edges) ||
            decide ((p.1.2, p.2) ∈ p.1.1.arcs) || decide ((p.2, p.1.2) ∈ p.1.1.arcs)))
      (encPair (encPair encMixedGraphInstance encNat) encNat) encBool by
    fun_prop).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_sameTwinBool :
    ComputableInPolyTime
      (fun p : ((MixedGraphInstance × List ℕ) × ℕ) × ℕ ↦
        sameTwinBool p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encMixedGraphInstance (encList encNat)) encNat) encNat)
      encBool := by
  let encQ := encPair (encPair (encPair encMixedGraphInstance (encList encNat)) encNat) encNat
  have hG : ComputableInPolyTime
      (fun p : (((MixedGraphInstance × List ℕ) × ℕ) × ℕ) ↦ p.1.1.1) encQ encMixedGraphInstance := by
    fun_prop
  have hV : ComputableInPolyTime
      (fun p : (((MixedGraphInstance × List ℕ) × ℕ) × ℕ) ↦ p.1.1.2) encQ (encList encNat) := by
    fun_prop
  have hu : ComputableInPolyTime
      (fun p : (((MixedGraphInstance × List ℕ) × ℕ) × ℕ) ↦ p.1.2) encQ encNat := by fun_prop
  have hv : ComputableInPolyTime
      (fun p : (((MixedGraphInstance × List ℕ) × ℕ) × ℕ) ↦ p.2) encQ encNat := by fun_prop
  refine ComputableInPolyTime.allWithInput hV ?_
  have hG' := hG.comp (ComputableInPolyTime.fst encQ encNat)
  have hu' := hu.comp (ComputableInPolyTime.fst encQ encNat)
  have hv' := hv.comp (ComputableInPolyTime.fst encQ encNat)
  have hw' := ComputableInPolyTime.snd encQ encNat
  have h1 : ComputableInPolyTime
      (fun q : (((MixedGraphInstance × List ℕ) × ℕ) × ℕ) × ℕ ↦ decide (q.2 = q.1.1.2))
      (encPair encQ encNat) encBool := by fun_prop
  have h2 : ComputableInPolyTime
      (fun q : (((MixedGraphInstance × List ℕ) × ℕ) × ℕ) × ℕ ↦ decide (q.2 = q.1.2))
      (encPair encQ encNat) encBool := by fun_prop
  have h3 : ComputableInPolyTime
      (fun q : (((MixedGraphInstance × List ℕ) × ℕ) × ℕ) × ℕ ↦
        uAdjBool q.1.1.1.1 q.1.1.2 q.2 == uAdjBool q.1.1.1.1 q.1.2 q.2)
      (encPair encQ encNat) encBool :=
    ComputableInPolyTime.beq
      (computableInPolyTime_uAdjBool.comp ((hG'.prod hu').prod hw'))
      (computableInPolyTime_uAdjBool.comp ((hG'.prod hv').prod hw'))
  exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_or' h1 h2) h3

private theorem computableInPolyTime_twinClasses :
    ComputableInPolyTime (fun p : MixedGraphInstance × List ℕ ↦ twinClasses p.1 p.2)
      (encPair encMixedGraphInstance (encList encNat)) (encList (encList encNat)) := by
  let encP := encPair encMixedGraphInstance (encList encNat)
  have hV : ComputableInPolyTime (fun p : MixedGraphInstance × List ℕ ↦ p.2)
      encP (encList encNat) := ComputableInPolyTime.snd _ _
  have hlen : ComputableInPolyTime (fun p : MixedGraphInstance × List ℕ ↦ p.2.length)
      encP encUnary := (ComputableInPolyTime.length_list encNat).comp hV
  have hreps : ComputableInPolyTime
      (fun p : MixedGraphInstance × List ℕ ↦
        (List.range p.2.length).filter fun i ↦
          !((List.range i).any fun j ↦
            sameTwinBool p.1 p.2 (p.2.getD j 0) (p.2.getD i 0)))
      encP (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hlen) ?_
    refine ComputableInPolyTime.bool_not.comp ?_
    refine ComputableInPolyTime.anyWithInput
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.snd encP encUnary)) ?_
    let encQ := encPair encP encUnary
    have hP := (ComputableInPolyTime.fst encP encUnary).comp
      (ComputableInPolyTime.fst encQ encUnary)
    have hV' := hV.comp hP
    have hi := (ComputableInPolyTime.snd encP encUnary).comp
      (ComputableInPolyTime.fst encQ encUnary)
    have hj := ComputableInPolyTime.snd encQ encUnary
    exact computableInPolyTime_sameTwinBool.comp
      ((hP.prod (ComputableInPolyTime.listGetDWithInput hV' hj 0)).prod
        (ComputableInPolyTime.listGetDWithInput hV' hi 0))
  refine ComputableInPolyTime.mapWithInput hreps ?_
  let encQ := encPair encP encUnary
  have hP := ComputableInPolyTime.fst encP encUnary
  have hV' := hV.comp hP
  have hi := ComputableInPolyTime.snd encP encUnary
  refine ComputableInPolyTime.filterWithInput hV' ?_
  have hP2 := hP.comp (ComputableInPolyTime.fst encQ encNat)
  have hV2 := hV'.comp (ComputableInPolyTime.fst encQ encNat)
  have hi2 := hi.comp (ComputableInPolyTime.fst encQ encNat)
  have hv2 := ComputableInPolyTime.snd encQ encNat
  exact computableInPolyTime_sameTwinBool.comp
    ((hP2.prod (ComputableInPolyTime.listGetDWithInput hV2 hi2 0)).prod hv2)

private theorem computableInPolyTime_ndCappedK :
    ComputableInPolyTime ndCappedK encMixedColoringInstance encUnary := by
  have hV : ComputableInPolyTime (fun x : MixedColoringInstance ↦ ndDedup x.graph.vertices)
      encMixedColoringInstance (encList encNat) :=
    computableInPolyTime_ndDedup.comp (by fun_prop)
  have hcap : ComputableInPolyTime
      (fun x : MixedColoringInstance ↦ (ndDedup x.graph.vertices).length + 1)
      encMixedColoringInstance encUnary :=
    ComputableInPolyTime.unary_add' ((ComputableInPolyTime.length_list encNat).comp hV)
      (ComputableInPolyTime.const 1)
  have hbits : ComputableInPolyTime (fun x : MixedColoringInstance ↦ (encNat x.k).reverse)
      encMixedColoringInstance encBits :=
    ComputableInPolyTime.bitsReverse.comp
      ((ComputableInPolyTime.of_eq (f := encNat) (encOut := encBits) fun _ ↦ rfl).comp
        (by fun_prop))
  exact ComputableInPolyTime.bitsBoundedBinaryValueWithInput hcap hbits

private theorem computableInPolyTime_ndPadExp :
    ComputableInPolyTime ndPadExp encMixedColoringInstance encUnary := by
  have hV : ComputableInPolyTime (fun x : MixedColoringInstance ↦ ndDedup x.graph.vertices)
      encMixedColoringInstance (encList encNat) :=
    computableInPolyTime_ndDedup.comp (by fun_prop)
  have hlenV : ComputableInPolyTime
      (fun x : MixedColoringInstance ↦ (ndDedup x.graph.vertices).length)
      encMixedColoringInstance encUnary := (ComputableInPolyTime.length_list encNat).comp hV
  have hd : ComputableInPolyTime
      (fun x : MixedColoringInstance ↦ (twinClasses x.graph (ndDedup x.graph.vertices)).length)
      encMixedColoringInstance encUnary :=
    (ComputableInPolyTime.length_list (encList encNat)).comp
      (computableInPolyTime_twinClasses.comp
        ((encMixedColoringInstance_graph_polyTime ComputableInPolyTime.id').prod hV))
  have hcond1 : ComputableInPolyTime (fun x : MixedColoringInstance ↦ !x.graph.isAcyclicBool)
      encMixedColoringInstance encBool :=
    ComputableInPolyTime.bool_not.comp
      (MixedGraphInstance.computableInPolyTime_isAcyclicBool.comp (by fun_prop))
  have hcond2 : ComputableInPolyTime
      (fun x : MixedColoringInstance ↦ decide ((ndDedup x.graph.vertices).length ≤ ndCappedK x))
      encMixedColoringInstance encBool :=
    ComputableInPolyTime.unary_le' hlenV computableInPolyTime_ndCappedK
  have hval : ComputableInPolyTime
      (fun x : MixedColoringInstance ↦
        (ndCappedK x + 1) *
          ((twinClasses x.graph (ndDedup x.graph.vertices)).length * ndCappedK x +
            (twinClasses x.graph (ndDedup x.graph.vertices)).length + 1))
      encMixedColoringInstance encUnary :=
    ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_add' computableInPolyTime_ndCappedK
        (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' hd computableInPolyTime_ndCappedK) hd)
        (ComputableInPolyTime.const 1))
  exact ComputableInPolyTime.ite' hcond1 (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.ite' hcond2 (ComputableInPolyTime.const 0) hval)

private theorem computableInPolyTime_isCliqueClassBool :
    ComputableInPolyTime (fun p : MixedGraphInstance × List ℕ ↦ isCliqueClassBool p.1 p.2)
      (encPair encMixedGraphInstance (encList encNat)) encBool := by
  have hlen : ComputableInPolyTime (fun p : MixedGraphInstance × List ℕ ↦ decide (2 ≤ p.2.length))
      (encPair encMixedGraphInstance (encList encNat)) encBool :=
    ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 2)
      ((ComputableInPolyTime.length_list encNat).comp (ComputableInPolyTime.snd _ _))
  have hu : ComputableInPolyTime (fun p : MixedGraphInstance × List ℕ ↦ p.2.getD 0 0)
      (encPair encMixedGraphInstance (encList encNat)) encNat :=
    ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.snd _ _)
      (ComputableInPolyTime.const 0) 0
  have hv : ComputableInPolyTime (fun p : MixedGraphInstance × List ℕ ↦ p.2.getD 1 0)
      (encPair encMixedGraphInstance (encList encNat)) encNat :=
    ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.snd _ _)
      (ComputableInPolyTime.const 1) 0
  have hadj := computableInPolyTime_uAdjBool.comp
    (((ComputableInPolyTime.fst encMixedGraphInstance (encList encNat)).prod hu).prod hv)
  have hite := ComputableInPolyTime.ite' hlen hadj (ComputableInPolyTime.const false)
  have heq : (fun p : MixedGraphInstance × List ℕ ↦
      if decide (2 ≤ p.2.length) = true then uAdjBool p.1 (p.2.getD 0 0) (p.2.getD 1 0)
      else false) = (fun p ↦ isCliqueClassBool p.1 p.2) := by
    funext ⟨G, C⟩
    cases C with
    | nil => simp
    | cons a rest =>
      cases rest with
      | nil => simp
      | cons b rest' => simp
  exact heq ▸ hite

private theorem computableInPolyTime_isIndepListBool :
    ComputableInPolyTime (fun p : MixedGraphInstance × List ℕ ↦ isIndepListBool p.1 p.2)
      (encPair encMixedGraphInstance (encList encNat)) encBool := by
  let encP := encPair encMixedGraphInstance (encList encNat)
  refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.snd encMixedGraphInstance _) ?_
  let encQ := encPair encP encNat
  refine ComputableInPolyTime.allWithInput
    ((ComputableInPolyTime.snd encMixedGraphInstance (encList encNat)).comp
      (ComputableInPolyTime.fst encP encNat)) ?_
  have hG := (ComputableInPolyTime.fst encMixedGraphInstance (encList encNat)).comp
    ((ComputableInPolyTime.fst encP encNat).comp (ComputableInPolyTime.fst encQ encNat))
  have hu := (ComputableInPolyTime.snd encP encNat).comp (ComputableInPolyTime.fst encQ encNat)
  have hv := ComputableInPolyTime.snd encQ encNat
  exact ComputableInPolyTime.bool_not.comp
    (computableInPolyTime_uAdjBool.comp ((hG.prod hu).prod hv))

private theorem computableInPolyTime_classOptions :
    ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × List ℕ ↦ classOptions p.1.1 p.1.2 p.2)
      (encPair (encPair encMixedGraphInstance (encList encNat)) (encList encNat))
      (encList (encList encNat)) := by
  let encP := encPair (encPair encMixedGraphInstance (encList encNat)) (encList encNat)
  have hG : ComputableInPolyTime (fun p : (MixedGraphInstance × List ℕ) × List ℕ ↦ p.1.1)
      encP encMixedGraphInstance := by fun_prop
  have hV0 : ComputableInPolyTime (fun p : (MixedGraphInstance × List ℕ) × List ℕ ↦ p.1.2)
      encP (encList encNat) := by fun_prop
  have hC : ComputableInPolyTime (fun p : (MixedGraphInstance × List ℕ) × List ℕ ↦ p.2)
      encP (encList encNat) := ComputableInPolyTime.snd _ _
  have hC0 : ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × List ℕ ↦ p.2.filter fun v ↦ decide (v ∈ p.1.2))
      encP (encList encNat) :=
    ComputableInPolyTime.filterWithInput hC
      (ComputableInPolyTime.decide_mem (hV0.comp (ComputableInPolyTime.fst encP encNat))
        (ComputableInPolyTime.snd encP encNat))
  have hcl : ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × List ℕ ↦ isCliqueClassBool p.1.1 p.2)
      encP encBool := computableInPolyTime_isCliqueClassBool.comp (hG.prod hC)
  have hbr1 : ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × List ℕ ↦
        [] :: (p.2.filter fun v ↦ decide (v ∈ p.1.2)).map fun v ↦ [v])
      encP (encList (encList encNat)) :=
    (ComputableInPolyTime.const []).cons'
      ((ComputableInPolyTime.map
        (ComputableInPolyTime.id'.cons' (ComputableInPolyTime.const []))).comp hC0)
  have hemp : ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × List ℕ ↦
        (p.2.filter fun v ↦ decide (v ∈ p.1.2)).isEmpty)
      encP encBool := (ComputableInPolyTime.listIsEmpty' encNat).comp hC0
  have hbr2 : ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × List ℕ ↦
        [[], p.2.filter fun v ↦ decide (v ∈ p.1.2)])
      encP (encList (encList encNat)) :=
    (ComputableInPolyTime.const []).cons' (hC0.cons' (ComputableInPolyTime.const []))
  exact ComputableInPolyTime.ite' hcl hbr1
    (ComputableInPolyTime.ite' hemp (ComputableInPolyTime.const [[]]) hbr2)

private theorem computableInPolyTime_candStep :
    ComputableInPolyTime
      (fun p : (((MixedGraphInstance × List ℕ) × ℕ) × List (List ℕ)) × List ℕ ↦
        candStep p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encMixedGraphInstance (encList encNat)) encUnary)
        (encList (encList encNat))) (encList encNat))
      (encList (encList encNat)) := by
  let encPar := encPair (encPair encMixedGraphInstance (encList encNat)) encUnary
  let encIn := encPair (encPair encPar (encList (encList encNat))) (encList encNat)
  have hG : ComputableInPolyTime
      (fun p : (((MixedGraphInstance × List ℕ) × ℕ) × List (List ℕ)) × List ℕ ↦ p.1.1.1.1)
      encIn encMixedGraphInstance := by fun_prop
  have hV0 : ComputableInPolyTime
      (fun p : (((MixedGraphInstance × List ℕ) × ℕ) × List (List ℕ)) × List ℕ ↦ p.1.1.1.2)
      encIn (encList encNat) := by fun_prop
  have hP : ComputableInPolyTime
      (fun p : (((MixedGraphInstance × List ℕ) × ℕ) × List (List ℕ)) × List ℕ ↦ p.1.1.2)
      encIn encUnary := by fun_prop
  have hacc : ComputableInPolyTime
      (fun p : (((MixedGraphInstance × List ℕ) × ℕ) × List (List ℕ)) × List ℕ ↦ p.1.2)
      encIn (encList (encList encNat)) := by fun_prop
  have hC : ComputableInPolyTime
      (fun p : (((MixedGraphInstance × List ℕ) × ℕ) × List (List ℕ)) × List ℕ ↦ p.2)
      encIn (encList encNat) := ComputableInPolyTime.snd _ _
  have hflat : ComputableInPolyTime
      (fun p : (((MixedGraphInstance × List ℕ) × ℕ) × List (List ℕ)) × List ℕ ↦
        p.1.2.flatMap fun I ↦ (classOptions p.1.1.1.1 p.1.1.1.2 p.2).map fun opt ↦ I ++ opt)
      encIn (encList (encList encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hacc ?_
    let encQ := encPair encIn (encList encNat)
    have hopts := computableInPolyTime_classOptions.comp
      ((((hG.prod hV0).prod hC)).comp (ComputableInPolyTime.fst encIn (encList encNat)))
    refine ComputableInPolyTime.mapWithInput hopts ?_
    exact (ComputableInPolyTime.listAppend encNat).comp
      (((ComputableInPolyTime.snd encIn (encList encNat)).comp
          (ComputableInPolyTime.fst encQ (encList encNat))).prod
        (ComputableInPolyTime.snd encQ (encList encNat)))
  have hfilt : ComputableInPolyTime
      (fun p : (((MixedGraphInstance × List ℕ) × ℕ) × List (List ℕ)) × List ℕ ↦
        (p.1.2.flatMap fun I ↦
          (classOptions p.1.1.1.1 p.1.1.1.2 p.2).map fun opt ↦ I ++ opt).filter
          (isIndepListBool p.1.1.1.1))
      encIn (encList (encList encNat)) :=
    ComputableInPolyTime.filterWithInput hflat
      (computableInPolyTime_isIndepListBool.comp
        ((hG.comp (ComputableInPolyTime.fst encIn (encList encNat))).prod
          (ComputableInPolyTime.snd encIn (encList encNat))))
  exact ComputableInPolyTime.listTakeWithInput hfilt hP

private theorem computableInPolyTime_candIndepZero :
    ComputableInPolyTime
      (fun p : ((MixedGraphInstance × List (List ℕ)) × ℕ) × List ℕ ↦
        candIndepZero p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encMixedGraphInstance (encList (encList encNat))) encUnary)
        (encList encNat))
      (encList (encList encNat)) := by
  let encA := encPair (encPair (encPair encMixedGraphInstance (encList (encList encNat))) encUnary)
    (encList encNat)
  have hG : ComputableInPolyTime
      (fun p : ((MixedGraphInstance × List (List ℕ)) × ℕ) × List ℕ ↦ p.1.1.1)
      encA encMixedGraphInstance := by fun_prop
  have hcl : ComputableInPolyTime
      (fun p : ((MixedGraphInstance × List (List ℕ)) × ℕ) × List ℕ ↦ p.1.1.2)
      encA (encList (encList encNat)) := by fun_prop
  have hP : ComputableInPolyTime
      (fun p : ((MixedGraphInstance × List (List ℕ)) × ℕ) × List ℕ ↦ p.1.2)
      encA encUnary := by fun_prop
  have hR : ComputableInPolyTime
      (fun p : ((MixedGraphInstance × List (List ℕ)) × ℕ) × List ℕ ↦ p.2)
      encA (encList encNat) := ComputableInPolyTime.snd _ _
  have hV0 : ComputableInPolyTime
      (fun p : ((MixedGraphInstance × List (List ℕ)) × ℕ) × List ℕ ↦
        p.2.filter fun v ↦ !ndHasIncoming p.1.1.1.arcs p.2 v)
      encA (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hR ?_
    refine ComputableInPolyTime.bool_not.comp ?_
    have hhas : ComputableInPolyTime
        (fun q : (List (ℕ × ℕ) × List ℕ) × ℕ ↦ ndHasIncoming q.1.1 q.1.2 q.2)
        (encPair (encPair (encList (encPair encNat encNat)) (encList encNat)) encNat) encBool :=
      (show ComputableInPolyTime
          (fun q : (List (ℕ × ℕ) × List ℕ) × ℕ ↦
            q.1.2.any fun u ↦ decide (u ≠ q.2) && decide ((u, q.2) ∈ q.1.1))
          (encPair (encPair (encList (encPair encNat encNat)) (encList encNat)) encNat) encBool by
        fun_prop).of_enc_eq fun _ ↦ rfl
    exact hhas.comp
      ((((encMixedGraphInstance_arcs_polyTime hG).prod hR).comp
        (ComputableInPolyTime.fst encA encNat)).prod (ComputableInPolyTime.snd encA encNat))
  refine ComputableInPolyTime.foldlWith
    (par := fun p : ((MixedGraphInstance × List (List ℕ)) × ℕ) × List ℕ ↦
      ((p.1.1.1, p.2.filter fun v ↦ !ndHasIncoming p.1.1.1.arcs p.2 v), p.1.2))
    (list := fun p ↦ p.1.1.2)
    (init := fun _ ↦ [[]])
    (step := fun par acc C ↦ candStep par.1.1 par.1.2 par.2 acc C)
    ((hG.prod hV0).prod hP) hcl (ComputableInPolyTime.const [[]]) computableInPolyTime_candStep
    (B := fun p ↦
      ((encA p).length + 1) * (2 * ((encA p).length * (2 * (encA p).length + 2)) + 2) + 8)
    (PolyBounded.of_forall_le 20 3 fun p ↦ cubic_bound_aux (encA p).length) ?_
  intro p i _
  set V0 := p.2.filter fun v ↦ !ndHasIncoming p.1.1.1.arcs p.2 v
  have hstep_inv : ∀ (cs : List (List ℕ)),
      let res := cs.foldl (candStep p.1.1.1 V0 p.1.2) [[]]
      res.length ≤ max 1 p.1.2 ∧
        ∀ I ∈ res, I.length ≤ (cs.flatten).length ∧ ∀ v ∈ I, v ∈ p.2 := by
    intro cs
    induction cs using List.reverseRecOn with
    | nil =>
      exact ⟨by simp, fun I hI ↦ by
        rw [List.mem_singleton.mp hI]
        exact ⟨by simp, fun _ h ↦ (List.not_mem_nil h).elim⟩⟩
    | append_singleton pref C ih =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.flatten_append,
        List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append]
      refine ⟨(List.length_take_le p.1.2 _).trans (le_max_right 1 p.1.2), fun I hI ↦ ?_⟩
      have h1 := List.mem_of_mem_take hI
      have h2 := (List.mem_filter.mp h1).1
      obtain ⟨I₀, hI₀, hmap⟩ := List.mem_flatMap.mp h2
      obtain ⟨opt, hopt, rfl⟩ := List.mem_map.mp hmap
      have hopt_prop : opt.length ≤ C.length ∧ ∀ v ∈ opt, v ∈ p.2 := by
        rw [classOptions_eq] at hopt
        dsimp only at hopt
        split_ifs at hopt
        · rcases List.mem_cons.mp hopt with rfl | hm
          · exact ⟨Nat.zero_le _, fun _ h ↦ (List.not_mem_nil h).elim⟩
          · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
            have hC_pos : 0 < C.length := List.length_pos_of_mem (List.mem_filter.mp hu).1
            exact ⟨hC_pos, fun w hw ↦ by
              rw [List.mem_singleton.mp hw]
              exact (List.mem_filter.mp (of_decide_eq_true (List.mem_filter.mp hu).2)).1⟩
        · rw [List.mem_singleton.mp hopt]
          exact ⟨Nat.zero_le _, fun _ h ↦ (List.not_mem_nil h).elim⟩
        · rcases List.mem_cons.mp hopt with rfl | h2'
          · exact ⟨Nat.zero_le _, fun _ h ↦ (List.not_mem_nil h).elim⟩
          · rw [List.mem_singleton.mp h2']
            exact ⟨List.length_filter_le _ C, fun w hw ↦
              (List.mem_filter.mp (of_decide_eq_true (List.mem_filter.mp hw).2)).1⟩
      obtain ⟨hI₀_len, hI₀_sub⟩ := ih.2 I₀ hI₀
      refine ⟨by rw [List.length_append]; omega, fun w hw ↦ ?_⟩
      rcases List.mem_append.mp hw with hw1 | hw2
      · exact hI₀_sub w hw1
      · exact hopt_prop.2 w hw2
  obtain ⟨hlen_res, hI_prop⟩ := hstep_inv (p.1.1.2.take i)
  have hP_le : p.1.2 ≤ (encA p).length := by
    have h1 : p.1.2 = (encUnary p.1.2).length := by simp [encUnary_apply]
    rw [h1]; enc_len [encA]
  have hR_le : (encList encNat p.2).length ≤ (encA p).length := by enc_len [encA]
  have hflat_le : ((p.1.1.2.take i).flatten).length ≤ (encA p).length := by
    have h1 : ((p.1.1.2.take i).flatten).length ≤ p.1.1.2.flatten.length := by
      have hsp := congrArg (fun xs ↦ xs.flatten.length) (List.take_append_drop i p.1.1.2)
      simp only [List.flatten_append, List.length_append] at hsp; omega
    have h2 : p.1.1.2.flatten.length ≤ (encList (encList encNat) p.1.1.2).length := by
      have aux : ∀ l : List (List ℕ), l.flatten.length ≤ (encList (encList encNat) l).length := by
        intro l; induction l with
        | nil => simp
        | cons a rest ihr =>
          simp only [List.flatten_cons, List.length_append, encList_cons, length_frame]
          have ha := length_le_length_encList encNat a
          omega
      exact aux p.1.1.2
    have h3 : (encList (encList encNat) p.1.1.2).length ≤ (encA p).length := by enc_len [encA]
    exact h1.trans (h2.trans h3)
  have hmem_len : ∀ I ∈ (p.1.1.2.take i).foldl (candStep p.1.1.1 V0 p.1.2) [[]],
      (encList encNat I).length ≤ (encA p).length * (2 * (encA p).length + 2) := by
    intro I hI
    obtain ⟨hIlen, hIsub⟩ := hI_prop I hI
    calc (encList encNat I).length
        ≤ I.length * (2 * (encList encNat p.2).length + 2) := length_encList_subset_le p.2 I hIsub
      _ ≤ (encA p).length * (2 * (encA p).length + 2) :=
          Nat.mul_le_mul (hIlen.trans hflat_le) (by omega)
  have hres_le := length_encList_le_of_mem_bound (encList encNat)
    ((encA p).length * (2 * (encA p).length + 2)) _ hmem_len
  have hlen_bound : ((p.1.1.2.take i).foldl (candStep p.1.1.1 V0 p.1.2) [[]]).length ≤
      (encA p).length + 1 := hlen_res.trans (by omega)
  exact hres_le.trans ((Nat.mul_le_mul_right _ hlen_bound).trans (Nat.le_add_right _ 8))

private theorem computableInPolyTime_ndBranchRound :
    ComputableInPolyTime
      (fun p : ((MixedGraphInstance × List (List ℕ)) × ℕ) × List (List ℕ) ↦
        ndBranchRound p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encMixedGraphInstance (encList (encList encNat))) encUnary)
        (encList (encList encNat)))
      (encList (encList encNat)) := by
  let encPar := encPair (encPair encMixedGraphInstance (encList (encList encNat))) encUnary
  let encIn := encPair encPar (encList (encList encNat))
  have hpar : ComputableInPolyTime
      (fun p : ((MixedGraphInstance × List (List ℕ)) × ℕ) × List (List ℕ) ↦ p.1)
      encIn encPar := ComputableInPolyTime.fst _ _
  have hP : ComputableInPolyTime
      (fun p : ((MixedGraphInstance × List (List ℕ)) × ℕ) × List (List ℕ) ↦ p.1.2)
      encIn encUnary := by fun_prop
  have hfr : ComputableInPolyTime
      (fun p : ((MixedGraphInstance × List (List ℕ)) × ℕ) × List (List ℕ) ↦ p.2)
      encIn (encList (encList encNat)) := ComputableInPolyTime.snd _ _
  refine ComputableInPolyTime.listTakeWithInput ?_ hP
  refine ComputableInPolyTime.flatMapWithInput hfr ?_
  let encQ := encPair encIn (encList encNat)
  have hcand := computableInPolyTime_candIndepZero.comp
    ((hpar.comp (ComputableInPolyTime.fst encIn (encList encNat))).prod
      (ComputableInPolyTime.snd encIn (encList encNat)))
  refine ComputableInPolyTime.mapWithInput hcand ?_
  let encQ2 := encPair encQ (encList encNat)
  have hR := (ComputableInPolyTime.snd encIn (encList encNat)).comp
    (ComputableInPolyTime.fst encQ (encList encNat))
  have hI := ComputableInPolyTime.snd encQ (encList encNat)
  refine ComputableInPolyTime.filterWithInput hR ?_
  have hmem := ComputableInPolyTime.decide_mem
    (hI.comp (ComputableInPolyTime.fst encQ2 encNat))
    (ComputableInPolyTime.snd encQ2 encNat)
  have hnot := ComputableInPolyTime.bool_not.comp hmem
  have heq : (fun q : (((((MixedGraphInstance × List (List ℕ)) × ℕ) × List (List ℕ)) ×
      List ℕ) × List ℕ) × ℕ ↦ !decide (q.2 ∈ q.1.2)) =
      (fun q ↦ decide (q.2 ∉ q.1.2)) := funext fun q ↦ by simp
  exact heq ▸ hnot

private theorem computableInPolyTime_solveNdPadded :
    ComputableInPolyTime solveNdPadded (encPair encMixedColoringInstance encUnary) encBool := by
  let encIn := encPair encMixedColoringInstance encUnary
  have hx : ComputableInPolyTime (fun p : MixedColoringInstance × ℕ ↦ p.1)
      encIn encMixedColoringInstance := ComputableInPolyTime.fst _ _
  have hP : ComputableInPolyTime (fun p : MixedColoringInstance × ℕ ↦ p.2)
      encIn encUnary := ComputableInPolyTime.snd _ _
  have hG : ComputableInPolyTime (fun p : MixedColoringInstance × ℕ ↦ p.1.graph)
      encIn encMixedGraphInstance := encMixedColoringInstance_graph_polyTime hx
  have hV : ComputableInPolyTime (fun p : MixedColoringInstance × ℕ ↦ ndDedup p.1.graph.vertices)
      encIn (encList encNat) :=
    computableInPolyTime_ndDedup.comp (encMixedGraphInstance_vertices_polyTime hG)
  have hlenV : ComputableInPolyTime
      (fun p : MixedColoringInstance × ℕ ↦ (ndDedup p.1.graph.vertices).length)
      encIn encUnary := (ComputableInPolyTime.length_list encNat).comp hV
  have hk : ComputableInPolyTime (fun p : MixedColoringInstance × ℕ ↦ ndCappedK p.1)
      encIn encUnary := computableInPolyTime_ndCappedK.comp hx
  have hcl : ComputableInPolyTime
      (fun p : MixedColoringInstance × ℕ ↦ twinClasses p.1.graph (ndDedup p.1.graph.vertices))
      encIn (encList (encList encNat)) :=
    computableInPolyTime_twinClasses.comp (hG.prod hV)
  have hcond1 : ComputableInPolyTime (fun p : MixedColoringInstance × ℕ ↦ !p.1.graph.isAcyclicBool)
      encIn encBool :=
    ComputableInPolyTime.bool_not.comp
      (MixedGraphInstance.computableInPolyTime_isAcyclicBool.comp hG)
  have hcond2 : ComputableInPolyTime
      (fun p : MixedColoringInstance × ℕ ↦
        decide ((ndDedup p.1.graph.vertices).length ≤ ndCappedK p.1))
      encIn encBool := ComputableInPolyTime.unary_le' hlenV hk
  have hcond3 : ComputableInPolyTime
      (fun p : MixedColoringInstance × ℕ ↦
        (twinClasses p.1.graph (ndDedup p.1.graph.vertices)).any fun C ↦
          isCliqueClassBool p.1.graph C && decide (ndCappedK p.1 < C.length))
      encIn encBool := by
    refine ComputableInPolyTime.anyWithInput hcl ?_
    have h1 := computableInPolyTime_isCliqueClassBool.comp
      ((hG.comp (ComputableInPolyTime.fst encIn (encList encNat))).prod
        (ComputableInPolyTime.snd encIn (encList encNat)))
    have h2 := ComputableInPolyTime.unary_lt'
      (hk.comp (ComputableInPolyTime.fst encIn (encList encNat)))
      ((ComputableInPolyTime.length_list encNat).comp
        (ComputableInPolyTime.snd encIn (encList encNat)))
    exact ComputableInPolyTime.bool_and' h1 h2
  have hiter : ComputableInPolyTime
      (fun p : MixedColoringInstance × ℕ ↦
        (ndBranchRound p.1.graph (twinClasses p.1.graph (ndDedup p.1.graph.vertices))
          p.2)^[ndCappedK p.1] [ndDedup p.1.graph.vertices])
      encIn (encList (encList encNat)) := by
    refine ComputableInPolyTime.iterateWith
      (par := fun p : MixedColoringInstance × ℕ ↦
        ((p.1.graph, twinClasses p.1.graph (ndDedup p.1.graph.vertices)), p.2))
      (count := fun p ↦ ndCappedK p.1)
      (init := fun p ↦ [ndDedup p.1.graph.vertices])
      (step := fun par fr ↦ ndBranchRound par.1.1 par.1.2 par.2 fr)
      ((hG.prod hcl).prod hP) hk (hV.cons' (ComputableInPolyTime.const []))
      computableInPolyTime_ndBranchRound
      (bound := fun p ↦
        ((encIn p).length + 1) * (2 * ((encIn p).length * (2 * (encIn p).length + 2)) + 2) + 8)
      (PolyBounded.of_forall_le 20 3 fun p ↦ cubic_bound_aux (encIn p).length) ?_
    intro p i _
    set V := ndDedup p.1.graph.vertices
    set classes := twinClasses p.1.graph V
    have hinv : ∀ r,
        ((ndBranchRound p.1.graph classes p.2)^[r] [V]).length ≤ max 1 p.2 ∧
        ∀ R ∈ (ndBranchRound p.1.graph classes p.2)^[r] [V],
          R.length ≤ V.length ∧ ∀ v ∈ R, v ∈ p.1.graph.vertices := by
      intro r
      induction r with
      | zero =>
        exact ⟨by simp, fun R hR ↦ by
          rw [List.mem_singleton.mp hR]
          exact ⟨le_rfl, fun v hv ↦ (mem_ndDedup_iff _ _).mp hv⟩⟩
      | succ r ih =>
        rw [Function.iterate_succ_apply']
        refine ⟨(List.length_take_le p.2 _).trans (le_max_right 1 p.2), fun R₁ hR₁ ↦ ?_⟩
        have h1 := List.mem_of_mem_take hR₁
        obtain ⟨R, hR, hmap⟩ := List.mem_flatMap.mp h1
        obtain ⟨I, _, rfl⟩ := List.mem_map.mp hmap
        obtain ⟨hRlen, hRsub⟩ := ih.2 R hR
        exact ⟨(List.length_filter_le _ R).trans hRlen,
          fun v hv ↦ hRsub v (List.mem_filter.mp hv).1⟩
    obtain ⟨hlen_fr, hR_prop⟩ := hinv i
    have hP_le : p.2 ≤ (encIn p).length := by
      have h1 : p.2 = (encUnary p.2).length := by simp [encUnary_apply]
      rw [h1]; enc_len [encIn]
    have hV_len_le : V.length ≤ (encIn p).length := by
      have h1 := (ndDedup_length_le p.1.graph.vertices).trans p.1.graph.length_vertices_le_enc
      have h2 : (encMixedGraphInstance p.1.graph).length ≤ (encIn p).length := by
        enc_len [encIn, encMixedColoringInstance_apply]
      exact h1.trans h2
    have hGV_le : (encList encNat p.1.graph.vertices).length ≤ (encIn p).length := by
      enc_len [encIn, encMixedColoringInstance_apply, encMixedGraphInstance_apply]
    have hmem_len : ∀ R ∈ (ndBranchRound p.1.graph classes p.2)^[i] [V],
        (encList encNat R).length ≤ (encIn p).length * (2 * (encIn p).length + 2) := by
      intro R hR
      obtain ⟨hRlen, hRsub⟩ := hR_prop R hR
      calc (encList encNat R).length
          ≤ R.length * (2 * (encList encNat p.1.graph.vertices).length + 2) :=
            length_encList_subset_le p.1.graph.vertices R hRsub
        _ ≤ (encIn p).length * (2 * (encIn p).length + 2) :=
            Nat.mul_le_mul (hRlen.trans hV_len_le) (by omega)
    have hres_le := length_encList_le_of_mem_bound (encList encNat)
      ((encIn p).length * (2 * (encIn p).length + 2)) _ hmem_len
    exact hres_le.trans
      ((Nat.mul_le_mul_right _ (hlen_fr.trans (by omega))).trans (Nat.le_add_right _ 8))
  have hany : ComputableInPolyTime
      (fun p : MixedColoringInstance × ℕ ↦
        ((ndBranchRound p.1.graph (twinClasses p.1.graph (ndDedup p.1.graph.vertices))
          p.2)^[ndCappedK p.1] [ndDedup p.1.graph.vertices]).any List.isEmpty)
      encIn encBool :=
    ComputableInPolyTime.anyWithInput hiter
      ((ComputableInPolyTime.listIsEmpty' encNat).comp
        (ComputableInPolyTime.snd encIn (encList encNat)))
  exact ComputableInPolyTime.ite' hcond1 (ComputableInPolyTime.const false)
    (ComputableInPolyTime.ite' hcond2 (ComputableInPolyTime.const true)
      (ComputableInPolyTime.ite' hcond3 (ComputableInPolyTime.const false) hany))

private theorem ndPadExp_le (x : MixedColoringInstance) :
    ndPadExp x ≤ (ndInstParam x + x.k + 1) *
      ((ndInstParam x + x.k) * (ndInstParam x + x.k) + (ndInstParam x + x.k) + 1) := by
  rw [ndPadExp_eq]; dsimp only
  split_ifs
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · rw [twinClasses_length_eq_nd, ndCappedK_eq]
    set m := min ((ndDedup x.graph.vertices).length + 1) x.k
    have hm : m ≤ x.k := Nat.min_le_right _ _
    set d := ndInstParam x
    have h1 : m + 1 ≤ d + x.k + 1 := by omega
    have h2 : d * m + d + 1 ≤ (d + x.k) * (d + x.k) + (d + x.k) + 1 := by
      have hdm : d * m ≤ (d + x.k) * (d + x.k) :=
        Nat.mul_le_mul (Nat.le_add_right d x.k) (by omega)
      omega
    exact Nat.mul_le_mul h1 h2

/-- `MixedColoring` is `FPT` parameterized by neighborhood diversity plus number of colors `k`. -/
theorem mixedColoring_fpt_nd_colors :
    MixedColoring ∈ FPT encMixedColoringInstance (fun x ↦ ndInstParam x + x.k) := by
  obtain ⟨C, D, hO⟩ :=
    ComputableInPolyTime.exists_computableInO_pad
      computableInPolyTime_solveNdPadded computableInPolyTime_ndPadExp
  let F : ℕ → ℕ := fun m ↦ C * 2 ^ (D * ((m + 1) * (m * m + m + 1)))
  have hFPT : ComputableInFPTTime (fun x ↦ solveNdPadded (x, 2 ^ ndPadExp x))
      encMixedColoringInstance encBool (fun x ↦ ndInstParam x + x.k) := by
    refine (hO.mono_le
      (T' := fun x ↦ F (ndInstParam x + x.k) * ((encMixedColoringInstance x).length + 1) ^ D)
      (S' := fun x ↦ F (ndInstParam x + x.k) * ((encMixedColoringInstance x).length + 1) ^ D)
      (fun x ↦ Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left D (ndPadExp_le x)))))
      (fun x ↦ Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left D (ndPadExp_le x)))))
      ).computableInFPTTime
  exact mem_FPT_iff_computableInFPTTime.mpr
    ⟨fun x ↦ solveNdPadded (x, 2 ^ ndPadExp x), hFPT, solveNdPadded_eq_true_iff⟩

/-- **Theorem 24 (`\label{thm:fpt-ndu-chrom}`, `paper.tex:1042–1070`)**:
`MixedColoring` is `FPT` parameterized by neighborhood diversity plus chromatic number. -/
theorem thm_fpt_ndu_chrom :
    MixedColoring ∈ FPT encMixedColoringInstance (fun x ↦ ndInstParam x + chiInstParam x) :=
  mixedColoring_fpt_of_fpt_colors (fun G ↦ G.toMixedGraph.neighborhoodDiversity)
    mixedColoring_fpt_nd_colors

end Papers.arxiv_2604_15274
