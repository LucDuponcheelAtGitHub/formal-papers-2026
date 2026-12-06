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

public import Papers.arxiv_2604_15274.TractabilityCwDecomp
public import Papers.arxiv_2604_15274.TractabilityCwSepTime

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Certificate for Width-`12w` Cut-Rank Decomposition (`arXiv:2604.15274`)

This module proves polynomial-time computability (`ComputableInPolyTime`) for `cwBuildDecomp`
(with unary width and budget parameters `w, P`) defined and verified in `TractabilityCwDecomp`.

## Main results

* `Papers.«arxiv-2604.15274».computableInPolyTime_cwBuildDecomp`: polynomial-time computability
  of `cwBuildDecomp`.
-/

public section

namespace Papers.arxiv_2604_15274

open Cslib.Complexity PaperLib Turing.MultiTapeTM

private theorem computableInPolyTime_cwCutBasis :
    ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × List ℕ ↦ cwCutBasis p.1.1 p.1.2 p.2)
      (encPair (encPair encMixedGraphInstance (encList encNat)) (encList encNat))
      (encList encNat) := by
  let encL := encList encNat
  let encGV := encPair encMixedGraphInstance encL
  let encIn := encPair encGV encL
  let TIn := (MixedGraphInstance × List ℕ) × List ℕ
  have hIn_GV : ComputableInPolyTime (fun p : TIn ↦ p.1) encIn encGV :=
    ComputableInPolyTime.fst encGV encL
  have hIn_W : ComputableInPolyTime (fun p : TIn ↦ p.2) encIn encL :=
    ComputableInPolyTime.snd encGV encL
  have hIn_G : ComputableInPolyTime (fun p : TIn ↦ p.1.1) encIn encMixedGraphInstance :=
    ((ComputableInPolyTime.fst encMixedGraphInstance encL).comp hIn_GV).of_enc_eq fun _ ↦ rfl
  have hIn_V : ComputableInPolyTime (fun p : TIn ↦ p.1.2) encIn encL :=
    ((ComputableInPolyTime.snd encMixedGraphInstance encL).comp hIn_GV).of_enc_eq fun _ ↦ rfl
  let encQ := encPair encIn encNat
  have hQ_p : ComputableInPolyTime (fun q : TIn × ℕ ↦ q.1) encQ encIn :=
    ComputableInPolyTime.fst encIn encNat
  have hQ_u : ComputableInPolyTime (fun q : TIn × ℕ ↦ q.2) encQ encNat :=
    ComputableInPolyTime.snd encIn encNat
  have hQ_G : ComputableInPolyTime (fun q : TIn × ℕ ↦ q.1.1.1) encQ encMixedGraphInstance :=
    (hIn_G.comp hQ_p).of_enc_eq fun _ ↦ rfl
  have hQ_W : ComputableInPolyTime (fun q : TIn × ℕ ↦ q.1.2) encQ encL :=
    (hIn_W.comp hQ_p).of_enc_eq fun _ ↦ rfl
  have hWc : ComputableInPolyTime
      (fun p : TIn ↦ p.1.2.filter fun v ↦ !(decide (v ∈ p.2))) encIn encL := by
    have hpred : ComputableInPolyTime (fun q : TIn × ℕ ↦ !(decide (q.2 ∈ q.1.2))) encQ encBool :=
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_mem hQ_W hQ_u)).of_enc_eq
        fun _ ↦ rfl
    exact ComputableInPolyTime.filterWithInput hIn_V hpred
  have hQ_Wc : ComputableInPolyTime
      (fun q : TIn × ℕ ↦ q.1.1.2.filter fun v ↦ !(decide (v ∈ q.1.2))) encQ encL :=
    (hWc.comp hQ_p).of_enc_eq fun _ ↦ rfl
  have hmat : ComputableInPolyTime
      (fun p : TIn ↦ cwCutMatrix p.1.1 p.1.2 p.2) encIn (encList (encList encGF4)) := by
    let encR := encPair encQ encNat
    have hR_q : ComputableInPolyTime (fun r : (TIn × ℕ) × ℕ ↦ r.1) encR encQ :=
      ComputableInPolyTime.fst encQ encNat
    have hR_v : ComputableInPolyTime (fun r : (TIn × ℕ) × ℕ ↦ r.2) encR encNat :=
      ComputableInPolyTime.snd encQ encNat
    have hR_G : ComputableInPolyTime (fun r : (TIn × ℕ) × ℕ ↦ r.1.1.1.1)
        encR encMixedGraphInstance := (hQ_G.comp hR_q).of_enc_eq fun _ ↦ rfl
    have hR_u : ComputableInPolyTime (fun r : (TIn × ℕ) × ℕ ↦ r.1.2) encR encNat :=
      (hQ_u.comp hR_q).of_enc_eq fun _ ↦ rfl
    have hent : ComputableInPolyTime
        (fun r : (TIn × ℕ) × ℕ ↦ gf4Entry r.1.1.1.1 r.1.2 r.2) encR encGF4 :=
      (computableInPolyTime_gf4Entry.comp ((hR_G.prod hR_u).prod hR_v)).of_enc_eq fun _ ↦ rfl
    have hrow : ComputableInPolyTime
        (fun q : TIn × ℕ ↦
          (q.1.1.2.filter fun v ↦ !(decide (v ∈ q.1.2))).map fun v ↦ gf4Entry q.1.1.1 q.2 v)
        encQ (encList encGF4) :=
      ComputableInPolyTime.mapWithInput hQ_Wc hent
    exact (ComputableInPolyTime.mapWithInput hIn_W hrow).of_enc_eq fun _ ↦ rfl
  have hbas : ComputableInPolyTime
      (fun p : TIn ↦
        gf4RowBasis (p.1.2.filter fun v ↦ !(decide (v ∈ p.2))).length (cwCutMatrix p.1.1 p.1.2 p.2))
      encIn (encList encUnary) :=
    (computableInPolyTime_gf4RowBasis.comp
      (((ComputableInPolyTime.length_list encNat).comp hWc).prod hmat)).of_enc_eq fun _ ↦ rfl
  let encQU := encPair encIn encUnary
  have hQU_W : ComputableInPolyTime (fun r : TIn × ℕ ↦ r.1.2) encQU encL :=
    (hIn_W.comp (ComputableInPolyTime.fst encIn encUnary)).of_enc_eq fun _ ↦ rfl
  have hQU_i : ComputableInPolyTime (fun r : TIn × ℕ ↦ r.2) encQU encUnary :=
    ComputableInPolyTime.snd encIn encUnary
  have hget : ComputableInPolyTime (fun r : TIn × ℕ ↦ r.1.2.getD r.2 0) encQU encNat :=
    ComputableInPolyTime.listGetDWithInput hQU_W hQU_i 0
  exact (ComputableInPolyTime.mapWithInput hbas hget).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_cwCutRank :
    ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × List ℕ ↦ cwCutRank p.1.1 p.1.2 p.2)
      (encPair (encPair encMixedGraphInstance (encList encNat)) (encList encNat))
      encUnary :=
  ((ComputableInPolyTime.length_list encNat).comp computableInPolyTime_cwCutBasis).of_enc_eq
    fun _ ↦ rfl

private theorem computableInPolyTime_cwBitstrings :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ cwBitstrings p.1 p.2)
      (encPair encUnary encUnary) (encList (encList encBool)) := by
  let encS := encList encBool
  let encL := encList encS
  let encIn := encPair encUnary encUnary
  let encStep := encPair (encPair encUnary encL) encUnary
  have hstep : ComputableInPolyTime
      (fun st : (ℕ × List (List Bool)) × ℕ ↦
        (st.1.2.flatMap fun s ↦ [s ++ [false], s ++ [true]]).take st.1.1)
      encStep encL := by
    have hS_1 : ComputableInPolyTime (fun st : (ℕ × List (List Bool)) × ℕ ↦ st.1)
        encStep (encPair encUnary encL) := ComputableInPolyTime.fst (encPair encUnary encL) encUnary
    have hS_P : ComputableInPolyTime (fun st : (ℕ × List (List Bool)) × ℕ ↦ st.1.1)
        encStep encUnary :=
      ((ComputableInPolyTime.fst encUnary encL).comp hS_1).of_enc_eq fun _ ↦ rfl
    have hS_acc : ComputableInPolyTime (fun st : (ℕ × List (List Bool)) × ℕ ↦ st.1.2)
        encStep encL :=
      ((ComputableInPolyTime.snd encUnary encL).comp hS_1).of_enc_eq fun _ ↦ rfl
    have hQ_s : ComputableInPolyTime (fun q : ((ℕ × List (List Bool)) × ℕ) × List Bool ↦ q.2)
        (encPair encStep encS) encS := ComputableInPolyTime.snd encStep encS
    have hpair : ComputableInPolyTime
        (fun q : ((ℕ × List (List Bool)) × ℕ) × List Bool ↦ [q.2 ++ [false], q.2 ++ [true]])
        (encPair encStep encS) encL :=
      (ComputableInPolyTime.listAppend' hQ_s (ComputableInPolyTime.const [false])).cons'
        ((ComputableInPolyTime.listAppend' hQ_s (ComputableInPolyTime.const [true])).cons'
          (ComputableInPolyTime.const []))
    have hflat : ComputableInPolyTime
        (fun st : (ℕ × List (List Bool)) × ℕ ↦
          st.1.2.flatMap fun s ↦ [s ++ [false], s ++ [true]]) encStep encL :=
      ComputableInPolyTime.flatMapWithInput hS_acc hpair
    exact ComputableInPolyTime.listTakeWithInput hflat hS_P
  refine (ComputableInPolyTime.foldlWith (encIn := encIn)
    (par := Prod.snd) (list := fun p : ℕ × ℕ ↦ List.range p.1)
    (init := fun _ ↦ ([[]] : List (List Bool)))
    (step := fun P acc _ ↦ (acc.flatMap fun s ↦ [s ++ [false], s ++ [true]]).take P)
    (ComputableInPolyTime.snd encUnary encUnary)
    ((ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary encUnary)).of_enc_eq
      fun _ ↦ rfl)
    (ComputableInPolyTime.const [[]]) hstep
    (B := fun p : ℕ × ℕ ↦ (p.2 + 1) * (2 * (4 * p.1) + 2))
    (PolyBounded.of_forall_le 32 2 fun p ↦ by
      set L := (encIn p).length
      have hlen : L = 2 * p.1 + 1 + p.2 := by simp [L, encIn, length_encPair, encUnary_apply]
      nlinarith)
    (fun p i hi ↦ ?_)).of_enc_eq fun _ ↦ rfl
  have hi' : i ≤ p.1 := by simpa using hi
  rw [List.take_range, Nat.min_eq_left hi']
  have hinv : ∀ t,
      let acc := (List.range t).foldl
        (fun acc _ ↦ (acc.flatMap fun s ↦ [s ++ [false], s ++ [true]]).take p.2) [[]]
      acc.length ≤ max 1 p.2 ∧ ∀ s ∈ acc, s.length = t := by
    intro t; induction t with
    | zero => exact ⟨by simp, fun s hs ↦ by rw [List.mem_singleton.mp hs]; rfl⟩
    | succ t ih =>
      dsimp only at ih ⊢
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨(List.length_take_le p.2 _).trans (le_max_right 1 p.2), fun s hs ↦ ?_⟩
      obtain ⟨s₀, hs₀, hm⟩ := List.mem_flatMap.mp (List.mem_of_mem_take hs)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> simp [ih.2 s₀ hs₀]
  obtain ⟨hl, hm⟩ := hinv i
  have h1 := mnd_encList_le_of_mem_le encS (4 * p.1) _ fun s hs ↦ by
    have hsb := mnd_encList_le_of_mem_le encBool 1 s fun b _ ↦ by simp [encBool_apply]
    have hsl := hm s hs
    dsimp only [encS]; omega
  exact h1.trans (Nat.mul_le_mul_right _ (by omega))

private theorem computableInPolyTime_cwCandSplit :
    ComputableInPolyTime
      (fun q : (((MixedGraphInstance × List ℕ) × List ℕ) × List ℕ) × List Bool ↦
        cwCandSplit q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encPair encMixedGraphInstance (encList encNat)) (encList encNat))
        (encList encNat)) (encList encBool))
      (encPair (encList encNat) (encList encNat)) := by
  let encL := encList encNat
  let encGV := encPair encMixedGraphInstance encL
  let encGVW := encPair encGV encL
  let encGVWS := encPair encGVW encL
  let encIn := encPair encGVWS (encList encBool)
  let TQ := (((MixedGraphInstance × List ℕ) × List ℕ) × List ℕ) × List Bool
  have hQ_1 : ComputableInPolyTime (fun q : TQ ↦ q.1) encIn encGVWS :=
    ComputableInPolyTime.fst encGVWS (encList encBool)
  have hQ_b : ComputableInPolyTime (fun q : TQ ↦ q.2) encIn (encList encBool) :=
    ComputableInPolyTime.snd encGVWS (encList encBool)
  have hQ_GVW : ComputableInPolyTime (fun q : TQ ↦ q.1.1) encIn encGVW :=
    ((ComputableInPolyTime.fst encGVW encL).comp hQ_1).of_enc_eq fun _ ↦ rfl
  have hQ_S : ComputableInPolyTime (fun q : TQ ↦ q.1.2) encIn encL :=
    ((ComputableInPolyTime.snd encGVW encL).comp hQ_1).of_enc_eq fun _ ↦ rfl
  have hQ_GV : ComputableInPolyTime (fun q : TQ ↦ q.1.1.1) encIn encGV :=
    ((ComputableInPolyTime.fst encGV encL).comp hQ_GVW).of_enc_eq fun _ ↦ rfl
  have hQ_W : ComputableInPolyTime (fun q : TQ ↦ q.1.1.2) encIn encL :=
    ((ComputableInPolyTime.snd encGV encL).comp hQ_GVW).of_enc_eq fun _ ↦ rfl
  have hRng : ComputableInPolyTime (fun q : TQ ↦ List.range q.1.2.length)
      encIn (encList encUnary) :=
    (ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length_list encNat).comp hQ_S)).of_enc_eq fun _ ↦ rfl
  let encQU := encPair encIn encUnary
  have hQU_q : ComputableInPolyTime (fun r : TQ × ℕ ↦ r.1) encQU encIn :=
    ComputableInPolyTime.fst encIn encUnary
  have hQU_i : ComputableInPolyTime (fun r : TQ × ℕ ↦ r.2) encQU encUnary :=
    ComputableInPolyTime.snd encIn encUnary
  have hQU_b : ComputableInPolyTime (fun r : TQ × ℕ ↦ r.1.2) encQU (encList encBool) :=
    (hQ_b.comp hQU_q).of_enc_eq fun _ ↦ rfl
  have hQU_S : ComputableInPolyTime (fun r : TQ × ℕ ↦ r.1.1.2) encQU encL :=
    (hQ_S.comp hQU_q).of_enc_eq fun _ ↦ rfl
  have hbit : ComputableInPolyTime (fun r : TQ × ℕ ↦ r.1.2.getD r.2 false) encQU encBool :=
    ComputableInPolyTime.listGetDWithInput hQU_b hQU_i false
  have hnbit : ComputableInPolyTime (fun r : TQ × ℕ ↦ !(r.1.2.getD r.2 false)) encQU encBool :=
    (ComputableInPolyTime.bool_not.comp hbit).of_enc_eq fun _ ↦ rfl
  have hgetS : ComputableInPolyTime (fun r : TQ × ℕ ↦ r.1.1.2.getD r.2 0) encQU encNat :=
    ComputableInPolyTime.listGetDWithInput hQU_S hQU_i 0
  have hA : ComputableInPolyTime
      (fun q : TQ ↦
        ((List.range q.1.2.length).filter fun i ↦ q.2.getD i false).map fun i ↦ q.1.2.getD i 0)
      encIn encL :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.filterWithInput hRng hbit) hgetS
  have hB : ComputableInPolyTime
      (fun q : TQ ↦
        ((List.range q.1.2.length).filter fun i ↦ !(q.2.getD i false)).map fun i ↦ q.1.2.getD i 0)
      encIn encL :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.filterWithInput hRng hnbit) hgetS
  let xFn : TQ → List ℕ := fun q ↦
    gf4SepCut q.1.1.1.1 q.1.1.1.2
      (((List.range q.1.2.length).filter fun i ↦ q.2.getD i false).map fun i ↦ q.1.2.getD i 0)
      (((List.range q.1.2.length).filter fun i ↦ !(q.2.getD i false)).map fun i ↦ q.1.2.getD i 0)
  have hX : ComputableInPolyTime xFn encIn encL :=
    (computableInPolyTime_gf4SepCut.comp ((hQ_GV.prod hA).prod hB)).of_enc_eq fun _ ↦ rfl
  let encQN := encPair encIn encNat
  have hQN_X : ComputableInPolyTime (fun r : TQ × ℕ ↦ xFn r.1) encQN encL :=
    (hX.comp (ComputableInPolyTime.fst encIn encNat)).of_enc_eq fun _ ↦ rfl
  have hQN_v : ComputableInPolyTime (fun r : TQ × ℕ ↦ r.2) encQN encNat :=
    ComputableInPolyTime.snd encIn encNat
  have hmemX : ComputableInPolyTime (fun r : TQ × ℕ ↦ decide (r.2 ∈ xFn r.1)) encQN encBool :=
    ComputableInPolyTime.decide_mem hQN_X hQN_v
  have hnmemX : ComputableInPolyTime (fun r : TQ × ℕ ↦ !(decide (r.2 ∈ xFn r.1))) encQN encBool :=
    (ComputableInPolyTime.bool_not.comp hmemX).of_enc_eq fun _ ↦ rfl
  exact ((ComputableInPolyTime.filterWithInput hQ_W hmemX).prod
    (ComputableInPolyTime.filterWithInput hQ_W hnmemX)).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_cwSplitNode :
    ComputableInPolyTime
      (fun p : CwDecompPar × List ℕ ↦ cwSplitNode p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encPair encMixedGraphInstance (encList encNat))
        (encPair encUnary encUnary)) (encList encNat))
      (encPair encBool (encPair (encList encNat) (encList encNat))) := by
  let encL := encList encNat
  let encGV := encPair encMixedGraphInstance encL
  let encPar := encPair encGV (encPair encUnary encUnary)
  let encIn := encPair encPar encL
  let TIn := CwDecompPar × List ℕ
  have hP_par : ComputableInPolyTime (fun p : TIn ↦ p.1) encIn encPar :=
    ComputableInPolyTime.fst encPar encL
  have hP_W : ComputableInPolyTime (fun p : TIn ↦ p.2) encIn encL :=
    ComputableInPolyTime.snd encPar encL
  have hP_GV : ComputableInPolyTime (fun p : TIn ↦ p.1.1) encIn encGV :=
    ((ComputableInPolyTime.fst encGV (encPair encUnary encUnary)).comp hP_par).of_enc_eq
      fun _ ↦ rfl
  have hP_wP : ComputableInPolyTime (fun p : TIn ↦ p.1.2) encIn (encPair encUnary encUnary) :=
    ((ComputableInPolyTime.snd encGV (encPair encUnary encUnary)).comp hP_par).of_enc_eq
      fun _ ↦ rfl
  have hP_w : ComputableInPolyTime (fun p : TIn ↦ p.1.2.1) encIn encUnary :=
    ((ComputableInPolyTime.fst encUnary encUnary).comp hP_wP).of_enc_eq fun _ ↦ rfl
  have hP_P : ComputableInPolyTime (fun p : TIn ↦ p.1.2.2) encIn encUnary :=
    ((ComputableInPolyTime.snd encUnary encUnary).comp hP_wP).of_enc_eq fun _ ↦ rfl
  have hR : ComputableInPolyTime (fun p : TIn ↦ 12 * p.1.2.1) encIn encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 12) hP_w
  have hS : ComputableInPolyTime
      (fun p : TIn ↦ cwCutBasis p.1.1.1 p.1.1.2 p.2) encIn encL :=
    (computableInPolyTime_cwCutBasis.comp (hP_GV.prod hP_W)).of_enc_eq fun _ ↦ rfl
  have hlt : ComputableInPolyTime
      (fun p : TIn ↦ decide ((cwCutBasis p.1.1.1 p.1.1.2 p.2).length < 12 * p.1.2.1))
      encIn encBool :=
    ComputableInPolyTime.unary_lt'
      (((ComputableInPolyTime.length_list encNat).comp hS).of_enc_eq fun _ ↦ rfl) hR
  have hW₁ : ComputableInPolyTime (fun p : TIn ↦ [p.2.headD 0]) encIn encL :=
    (((ComputableInPolyTime.headD 0).comp hP_W).of_enc_eq fun _ ↦ rfl).cons'
      (ComputableInPolyTime.const [])
  have hW₂ : ComputableInPolyTime (fun p : TIn ↦ p.2.tail) encIn encL :=
    ((ComputableInPolyTime.listTail encNat).comp hP_W).of_enc_eq fun _ ↦ rfl
  have hrk1 : ComputableInPolyTime
      (fun p : TIn ↦ cwCutRank p.1.1.1 p.1.1.2 [p.2.headD 0]) encIn encUnary :=
    (computableInPolyTime_cwCutRank.comp (hP_GV.prod hW₁)).of_enc_eq fun _ ↦ rfl
  have hrk2 : ComputableInPolyTime
      (fun p : TIn ↦ cwCutRank p.1.1.1 p.1.1.2 p.2.tail) encIn encUnary :=
    (computableInPolyTime_cwCutRank.comp (hP_GV.prod hW₂)).of_enc_eq fun _ ↦ rfl
  have hbr1 : ComputableInPolyTime
      (fun p : TIn ↦
        if !([p.2.headD 0].isEmpty) && !(p.2.tail.isEmpty) &&
            decide (cwCutRank p.1.1.1 p.1.1.2 [p.2.headD 0] ≤ 12 * p.1.2.1) &&
            decide (cwCutRank p.1.1.1 p.1.1.2 p.2.tail ≤ 12 * p.1.2.1) then
          (true, ([p.2.headD 0], p.2.tail))
        else (false, ([], [])))
      encIn (encPair encBool (encPair encL encL)) :=
    (ComputableInPolyTime.ite'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and'
            (ComputableInPolyTime.bool_not.comp
              ((ComputableInPolyTime.listIsEmpty' encNat).comp hW₁))
            (ComputableInPolyTime.bool_not.comp
              ((ComputableInPolyTime.listIsEmpty' encNat).comp hW₂)))
          (ComputableInPolyTime.unary_le' hrk1 hR))
        (ComputableInPolyTime.unary_le' hrk2 hR))
      ((ComputableInPolyTime.const true).prod (hW₁.prod hW₂))
      (ComputableInPolyTime.const (false, ([], [])))).of_enc_eq fun _ ↦ rfl
  have hbits : ComputableInPolyTime
      (fun p : TIn ↦ cwBitstrings (12 * p.1.2.1) p.1.2.2) encIn (encList (encList encBool)) :=
    (computableInPolyTime_cwBitstrings.comp (hR.prod hP_P)).of_enc_eq fun _ ↦ rfl
  let encQ := encPair encIn (encList encBool)
  let TQ := TIn × List Bool
  have hQ_p : ComputableInPolyTime (fun q : TQ ↦ q.1) encQ encIn :=
    ComputableInPolyTime.fst encIn (encList encBool)
  have hQ_b : ComputableInPolyTime (fun q : TQ ↦ q.2) encQ (encList encBool) :=
    ComputableInPolyTime.snd encIn (encList encBool)
  have hQ_GV : ComputableInPolyTime (fun q : TQ ↦ q.1.1.1) encQ encGV :=
    (hP_GV.comp hQ_p).of_enc_eq fun _ ↦ rfl
  have hQ_W : ComputableInPolyTime (fun q : TQ ↦ q.1.2) encQ encL :=
    (hP_W.comp hQ_p).of_enc_eq fun _ ↦ rfl
  have hQ_w : ComputableInPolyTime (fun q : TQ ↦ q.1.1.2.1) encQ encUnary :=
    (hP_w.comp hQ_p).of_enc_eq fun _ ↦ rfl
  have hQ_R : ComputableInPolyTime (fun q : TQ ↦ 12 * q.1.1.2.1) encQ encUnary :=
    (hR.comp hQ_p).of_enc_eq fun _ ↦ rfl
  have hQ_S : ComputableInPolyTime
      (fun q : TQ ↦ cwCutBasis q.1.1.1.1 q.1.1.1.2 q.1.2) encQ encL :=
    (hS.comp hQ_p).of_enc_eq fun _ ↦ rfl
  have hQ_sp : ComputableInPolyTime
      (fun q : TQ ↦ cwCandSplit q.1.1.1.1 q.1.1.1.2 q.1.2
        (cwCutBasis q.1.1.1.1 q.1.1.1.2 q.1.2) q.2) encQ (encPair encL encL) :=
    (computableInPolyTime_cwCandSplit.comp
      (((hQ_GV.prod hQ_W).prod hQ_S).prod hQ_b)).of_enc_eq fun _ ↦ rfl
  have hQ_sp1 : ComputableInPolyTime
      (fun q : TQ ↦ (cwCandSplit q.1.1.1.1 q.1.1.1.2 q.1.2
        (cwCutBasis q.1.1.1.1 q.1.1.1.2 q.1.2) q.2).1) encQ encL :=
    ((ComputableInPolyTime.fst encL encL).comp hQ_sp).of_enc_eq fun _ ↦ rfl
  have hQ_sp2 : ComputableInPolyTime
      (fun q : TQ ↦ (cwCandSplit q.1.1.1.1 q.1.1.1.2 q.1.2
        (cwCutBasis q.1.1.1.1 q.1.1.1.2 q.1.2) q.2).2) encQ encL :=
    ((ComputableInPolyTime.snd encL encL).comp hQ_sp).of_enc_eq fun _ ↦ rfl
  have hpred_ok : ComputableInPolyTime
      (fun q : TQ ↦ cwCandOk q.1.1.1.1 q.1.1.1.2 q.1.2
        (cwCutBasis q.1.1.1.1 q.1.1.1.2 q.1.2) q.1.1.2.1 q.2) encQ encBool := by
    let encQU := encPair encQ encUnary
    have hQU_q := ComputableInPolyTime.fst encQ encUnary
    have hQU_i := ComputableInPolyTime.snd encQ encUnary
    have hQU_b : ComputableInPolyTime (fun r : TQ × ℕ ↦ r.1.2) encQU (encList encBool) :=
      (hQ_b.comp hQU_q).of_enc_eq fun _ ↦ rfl
    have hQU_S : ComputableInPolyTime
        (fun r : TQ × ℕ ↦ cwCutBasis r.1.1.1.1.1 r.1.1.1.1.2 r.1.1.2) encQU encL :=
      (hQ_S.comp hQU_q).of_enc_eq fun _ ↦ rfl
    have hRng : ComputableInPolyTime
        (fun q : TQ ↦ List.range (cwCutBasis q.1.1.1.1 q.1.1.1.2 q.1.2).length)
        encQ (encList encUnary) :=
      (ComputableInPolyTime.range.comp
        ((ComputableInPolyTime.length_list encNat).comp hQ_S)).of_enc_eq fun _ ↦ rfl
    have hbit : ComputableInPolyTime (fun r : TQ × ℕ ↦ r.1.2.getD r.2 false) encQU encBool :=
      ComputableInPolyTime.listGetDWithInput hQU_b hQU_i false
    have hgetS : ComputableInPolyTime
        (fun r : TQ × ℕ ↦ (cwCutBasis r.1.1.1.1.1 r.1.1.1.1.2 r.1.1.2).getD r.2 0) encQU encNat :=
      ComputableInPolyTime.listGetDWithInput hQU_S hQU_i 0
    have hAq : ComputableInPolyTime
        (fun q : TQ ↦
          ((List.range (cwCutBasis q.1.1.1.1 q.1.1.1.2 q.1.2).length).filter
            fun i ↦ q.2.getD i false).map fun i ↦ (cwCutBasis q.1.1.1.1 q.1.1.1.2 q.1.2).getD i 0)
        encQ encL :=
      ComputableInPolyTime.mapWithInput (ComputableInPolyTime.filterWithInput hRng hbit) hgetS
    have hAlen := ((ComputableInPolyTime.length_list encNat).comp hAq).of_enc_eq fun _ ↦ rfl
    have h4w := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hQ_w
    have h8w := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 8) hQ_w
    have hrks1 := (computableInPolyTime_cwCutRank.comp (hQ_GV.prod hQ_sp1)).of_enc_eq fun _ ↦ rfl
    have hrks2 := (computableInPolyTime_cwCutRank.comp (hQ_GV.prod hQ_sp2)).of_enc_eq fun _ ↦ rfl
    exact (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and'
            (ComputableInPolyTime.bool_and'
              (ComputableInPolyTime.unary_le' h4w hAlen)
              (ComputableInPolyTime.unary_le' hAlen h8w))
            (ComputableInPolyTime.bool_not.comp
              ((ComputableInPolyTime.listIsEmpty' encNat).comp hQ_sp1)))
          (ComputableInPolyTime.bool_not.comp
            ((ComputableInPolyTime.listIsEmpty' encNat).comp hQ_sp2)))
        (ComputableInPolyTime.unary_le' hrks1 hQ_R))
      (ComputableInPolyTime.unary_le' hrks2 hQ_R)).of_enc_eq fun _ ↦ rfl
  have hfind : ComputableInPolyTime
      (fun p : TIn ↦
        (cwBitstrings (12 * p.1.2.1) p.1.2.2).find?
          (cwCandOk p.1.1.1 p.1.1.2 p.2 (cwCutBasis p.1.1.1 p.1.1.2 p.2) p.1.2.1))
      encIn (encOption (encList encBool)) :=
    ComputableInPolyTime.findWithInput hbits hpred_ok
  have hbr2 : ComputableInPolyTime
      (fun p : TIn ↦
        ((cwBitstrings (12 * p.1.2.1) p.1.2.2).find?
          (cwCandOk p.1.1.1 p.1.1.2 p.2 (cwCutBasis p.1.1.1 p.1.1.2 p.2) p.1.2.1)).elim
            (false, ([], []))
            (fun b ↦
              (true, cwCandSplit p.1.1.1 p.1.1.2 p.2 (cwCutBasis p.1.1.1 p.1.1.2 p.2) b)))
      encIn (encPair encBool (encPair encL encL)) :=
    ComputableInPolyTime.optionElimWithInput hfind
      (ComputableInPolyTime.const (false, ([], [])))
      ((ComputableInPolyTime.const true).prod hQ_sp)
  exact (ComputableInPolyTime.ite' hlt hbr1 hbr2).of_enc_eq fun _ ↦ rfl

/-- Polynomial-time computability of `cwBuildDecomp` (with unary `w, P`). -/
theorem computableInPolyTime_cwBuildDecomp :
    ComputableInPolyTime
      (fun p : CwDecompPar ↦ cwBuildDecomp p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encMixedGraphInstance (encList encNat)) (encPair encUnary encUnary))
      (encPair encBool (encList encCwNode)) := by
  let encL := encList encNat
  let encGV := encPair encMixedGraphInstance encL
  let encPar := encPair encGV (encPair encUnary encUnary)
  let encSt : CwDecompState ↪ List Bool := encPair (encPair encBool encUnary) (encList encCwNode)
  have hP_GV : ComputableInPolyTime (fun p : CwDecompPar ↦ p.1) encPar encGV :=
    ComputableInPolyTime.fst encGV (encPair encUnary encUnary)
  have hP_V : ComputableInPolyTime (fun p : CwDecompPar ↦ p.1.2) encPar encL :=
    ((ComputableInPolyTime.snd encMixedGraphInstance encL).comp hP_GV).of_enc_eq fun _ ↦ rfl
  have hstep : ComputableInPolyTime (fun q : CwDecompPar × CwDecompState ↦ cwDecompStep q.1 q.2)
      (encPair encPar encSt) encSt := by
    let encQ := encPair encPar encSt
    let TQ := CwDecompPar × CwDecompState
    have hQ_par : ComputableInPolyTime (fun q : TQ ↦ q.1) encQ encPar :=
      ComputableInPolyTime.fst encPar encSt
    have hQ_st : ComputableInPolyTime (fun q : TQ ↦ q.2) encQ encSt :=
      ComputableInPolyTime.snd encPar encSt
    have hQ_hdr : ComputableInPolyTime (fun q : TQ ↦ q.2.1) encQ (encPair encBool encUnary) :=
      ((ComputableInPolyTime.fst (encPair encBool encUnary) (encList encCwNode)).comp
        hQ_st).of_enc_eq fun _ ↦ rfl
    have hQ_ok : ComputableInPolyTime (fun q : TQ ↦ q.2.1.1) encQ encBool :=
      ((ComputableInPolyTime.fst encBool encUnary).comp hQ_hdr).of_enc_eq fun _ ↦ rfl
    have hQ_cur : ComputableInPolyTime (fun q : TQ ↦ q.2.1.2) encQ encUnary :=
      ((ComputableInPolyTime.snd encBool encUnary).comp hQ_hdr).of_enc_eq fun _ ↦ rfl
    have hQ_nodes : ComputableInPolyTime (fun q : TQ ↦ q.2.2) encQ (encList encCwNode) :=
      ((ComputableInPolyTime.snd (encPair encBool encUnary) (encList encCwNode)).comp
        hQ_st).of_enc_eq fun _ ↦ rfl
    have hQ_nlen : ComputableInPolyTime (fun q : TQ ↦ q.2.2.length) encQ encUnary :=
      ((ComputableInPolyTime.length_list encCwNode).comp hQ_nodes).of_enc_eq fun _ ↦ rfl
    have hstop : ComputableInPolyTime
        (fun q : TQ ↦ !q.2.1.1 || decide (q.2.2.length ≤ q.2.1.2)) encQ encBool :=
      (ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.bool_not.comp hQ_ok)
        (ComputableInPolyTime.unary_le' hQ_nlen hQ_cur)).of_enc_eq fun _ ↦ rfl
    have hW : ComputableInPolyTime
        (fun q : TQ ↦ (q.2.2.getD q.2.1.2 ([], (0, 0))).1) encQ encL :=
      ((ComputableInPolyTime.fst encL (encPair encUnary encUnary)).comp
        (ComputableInPolyTime.listGetDWithInput hQ_nodes hQ_cur ([], (0, 0)))).of_enc_eq
        fun _ ↦ rfl
    have hleaf : ComputableInPolyTime
        (fun q : TQ ↦ decide ((q.2.2.getD q.2.1.2 ([], (0, 0))).1.length ≤ 1)) encQ encBool :=
      ComputableInPolyTime.unary_le'
        (((ComputableInPolyTime.length_list encNat).comp hW).of_enc_eq fun _ ↦ rfl)
        (ComputableInPolyTime.const 1)
    let spFn : TQ → Bool × (List ℕ × List ℕ) := fun q ↦
      cwSplitNode q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 (q.2.2.getD q.2.1.2 ([], (0, 0))).1
    have hsp : ComputableInPolyTime spFn encQ (encPair encBool (encPair encL encL)) :=
      (computableInPolyTime_cwSplitNode.comp (hQ_par.prod hW)).of_enc_eq fun _ ↦ rfl
    have hsp1 : ComputableInPolyTime (fun q : TQ ↦ (spFn q).1) encQ encBool :=
      ((ComputableInPolyTime.fst encBool (encPair encL encL)).comp hsp).of_enc_eq fun _ ↦ rfl
    have hsp2 : ComputableInPolyTime (fun q : TQ ↦ (spFn q).2) encQ (encPair encL encL) :=
      ((ComputableInPolyTime.snd encBool (encPair encL encL)).comp hsp).of_enc_eq fun _ ↦ rfl
    have hsp21 : ComputableInPolyTime (fun q : TQ ↦ (spFn q).2.1) encQ encL :=
      ((ComputableInPolyTime.fst encL encL).comp hsp2).of_enc_eq fun _ ↦ rfl
    have hsp22 : ComputableInPolyTime (fun q : TQ ↦ (spFn q).2.2) encQ encL :=
      ((ComputableInPolyTime.snd encL encL).comp hsp2).of_enc_eq fun _ ↦ rfl
    have hupd : ComputableInPolyTime
        (fun q : TQ ↦
          (List.range q.2.2.length).map fun j ↦
            if decide (j = q.2.1.2) then
              ((q.2.2.getD q.2.1.2 ([], (0, 0))).1, (q.2.2.length, q.2.2.length + 1))
            else q.2.2.getD j ([], (0, 0))) encQ (encList encCwNode) := by
      let encR := encPair encQ encUnary
      have hR_q := ComputableInPolyTime.fst encQ encUnary
      have hR_j : ComputableInPolyTime (fun r : TQ × ℕ ↦ r.2) encR encUnary :=
        ComputableInPolyTime.snd encQ encUnary
      have hR_cur : ComputableInPolyTime (fun r : TQ × ℕ ↦ r.1.2.1.2) encR encUnary :=
        (hQ_cur.comp hR_q).of_enc_eq fun _ ↦ rfl
      have hR_nodes : ComputableInPolyTime (fun r : TQ × ℕ ↦ r.1.2.2) encR (encList encCwNode) :=
        (hQ_nodes.comp hR_q).of_enc_eq fun _ ↦ rfl
      have hR_len : ComputableInPolyTime (fun r : TQ × ℕ ↦ r.1.2.2.length) encR encUnary :=
        (hQ_nlen.comp hR_q).of_enc_eq fun _ ↦ rfl
      have hR_W : ComputableInPolyTime
          (fun r : TQ × ℕ ↦ (r.1.2.2.getD r.1.2.1.2 ([], (0, 0))).1) encR encL :=
        (hW.comp hR_q).of_enc_eq fun _ ↦ rfl
      have hbody : ComputableInPolyTime
          (fun r : TQ × ℕ ↦
            if decide (r.2 = r.1.2.1.2) then
              ((r.1.2.2.getD r.1.2.1.2 ([], (0, 0))).1, (r.1.2.2.length, r.1.2.2.length + 1))
            else r.1.2.2.getD r.2 ([], (0, 0))) encR encCwNode :=
        ComputableInPolyTime.ite'
          (ComputableInPolyTime.decide_eq' hR_j hR_cur)
          (hR_W.prod
            (hR_len.prod (ComputableInPolyTime.unary_add' hR_len (ComputableInPolyTime.const 1))))
          (ComputableInPolyTime.listGetDWithInput hR_nodes hR_j ([], (0, 0)))
      exact ComputableInPolyTime.mapWithInput
        ((ComputableInPolyTime.range.comp hQ_nlen).of_enc_eq fun _ ↦ rfl) hbody
    have hch : ComputableInPolyTime
        (fun q : TQ ↦ [((spFn q).2.1, (0, 0)), ((spFn q).2.2, (0, 0))]) encQ (encList encCwNode) :=
      (hsp21.prod (ComputableInPolyTime.const (0, 0))).cons'
        ((hsp22.prod (ComputableInPolyTime.const (0, 0))).cons' (ComputableInPolyTime.const []))
    have hcur1 : ComputableInPolyTime (fun q : TQ ↦ q.2.1.2 + 1) encQ encUnary :=
      ComputableInPolyTime.unary_add' hQ_cur (ComputableInPolyTime.const 1)
    exact (ComputableInPolyTime.ite' hstop hQ_st
      (ComputableInPolyTime.ite' hleaf
        (((ComputableInPolyTime.const true).prod hcur1).prod hQ_nodes)
        (ComputableInPolyTime.ite' (ComputableInPolyTime.bool_not.comp hsp1)
          (((ComputableInPolyTime.const false).prod hQ_cur).prod hQ_nodes)
          (((ComputableInPolyTime.const true).prod hcur1).prod
            (ComputableInPolyTime.listAppend' hupd hch))))).of_enc_eq fun _ ↦ rfl
  have hinit : ComputableInPolyTime
      (fun p : CwDecompPar ↦ ((true, 0), [(p.1.2, (0, 0))])) encPar encSt :=
    (ComputableInPolyTime.const (true, 0)).prod
      ((hP_V.prod (ComputableInPolyTime.const (0, 0))).cons' (ComputableInPolyTime.const []))
  have hiter : ComputableInPolyTime
      (fun p : CwDecompPar ↦ (cwDecompStep p)^[2 * p.1.2.length] ((true, 0), [(p.1.2, (0, 0))]))
      encPar encSt := by
    refine ComputableInPolyTime.iterateWith ComputableInPolyTime.id'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
        (((ComputableInPolyTime.length_list encNat).comp hP_V).of_enc_eq fun _ ↦ rfl))
      hinit hstep
      (bound := fun p ↦ 256 * ((encPar p).length + 1) ^ 2)
      (PolyBounded.of_forall_le 256 2 fun _ ↦ le_rfl)
      (fun p i hi ↦ ?_)
    set L := (encPar p).length
    have hV_enc : (encList encNat p.1.2).length ≤ L := by
      simp only [L, encPar, encGV, encL, length_encPair]; omega
    have hV_len : p.1.2.length ≤ L := (length_le_length_encList encNat p.1.2).trans hV_enc
    obtain ⟨h1, h2, h3⟩ := cwDecompStep_iter_bounds p i
    have hi2 : i ≤ 2 * L := hi.trans (Nat.mul_le_mul_left 2 hV_len)
    set fin := (cwDecompStep p)^[i] ((true, 0), [(p.1.2, (0, 0))])
    have hnodes_enc :
        (encList encCwNode fin.2).length ≤ (4 * L + 1) * (2 * (2 * L + 12 * L + 5) + 2) := by
      refine (mnd_encList_le_of_mem_le encCwNode (2 * L + 12 * L + 5) fin.2 fun nd hnd ↦ ?_).trans
        (Nat.mul_le_mul_right _ (by omega))
      obtain ⟨hsub, hl, hr⟩ := h3 nd hnd
      have hW_e := (mnd_encList_sublist_le encNat hsub).trans hV_enc
      rw [length_encCwNode]
      omega
    simp only [encSt, length_encPair, encBool_apply, List.length_singleton, encUnary_apply,
      List.length_replicate]
    nlinarith
  have hok_out : ComputableInPolyTime
      (fun p : CwDecompPar ↦
        let fin := (cwDecompStep p)^[2 * p.1.2.length] ((true, 0), [(p.1.2, (0, 0))])
        fin.1.1 && decide (fin.2.length ≤ fin.1.2))
      encPar encBool :=
    (ComputableInPolyTime.bool_and'
      ((ComputableInPolyTime.fst encBool encUnary).comp
        ((ComputableInPolyTime.fst (encPair encBool encUnary) (encList encCwNode)).comp hiter))
      (ComputableInPolyTime.unary_le'
        ((ComputableInPolyTime.length_list encCwNode).comp
          ((ComputableInPolyTime.snd (encPair encBool encUnary) (encList encCwNode)).comp hiter))
        ((ComputableInPolyTime.snd encBool encUnary).comp
          ((ComputableInPolyTime.fst (encPair encBool encUnary) (encList encCwNode)).comp
            hiter)))).of_enc_eq fun _ ↦ rfl
  exact (ComputableInPolyTime.ite'
    ((ComputableInPolyTime.listIsEmpty' encNat).comp hP_V)
    (ComputableInPolyTime.const (true, []))
    (hok_out.prod
      ((ComputableInPolyTime.snd (encPair encBool encUnary) (encList encCwNode)).comp
        hiter))).of_enc_eq fun _ ↦ rfl

end Papers.arxiv_2604_15274
